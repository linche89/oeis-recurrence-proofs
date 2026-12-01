// Find polynomial recurrences for an actual modular sequence by interpolation.
// Dependencies: NTL and the NTL backend of https://github.com/vneiger/pml.
// Input lines: n followed by a(n) mod p, indexed consecutively from zero.
// Run: guess_sequence_pml PRIME ORDER TRAIN INPUT.txt OUTPUT.txt [verify]
// Candidate polynomials are stored in increasing shift and coefficient order.
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include "mat_lzz_pX_interpolant.h"
#include "mat_lzz_pX_approximant.h"
#include "lzz_pX_CRT.h"

PML_CLIENT

// For B(x)=sum a(n+4)x^n approximate (B,theta B,...,theta^d B,1).
// A polynomial of degree <r in the last column holds the first r
// boundary coefficients of a recurrence with shifts 0,...,r.
int guess_differential(const std::vector<long>& terms, long degree, long train,
                       const char* output_path, bool verify) {
    const long columns=degree+2, last=columns-1, count=long(terms.size())-4;
    Mat<zz_pX> full, fitted, basis;
    full.SetDims(columns,1);
    fitted.SetDims(columns,1);
    for (long n=0;n<count;++n) {
        zz_p value=to_zz_p(terms[n+4]), point=to_zz_p(n);
        for (long j=0;j<=degree;++j) {
            SetCoeff(full[j][0],n,value);
            value*=point;
        }
    }
    set(full[last][0]);
    for (long j=0;j<columns;++j) trunc(fitted[j][0],full[j][0],train);
    VecLong shift(columns,0);
    shift[last]=1;
    VecLong degrees=shift;
    const auto start=std::chrono::steady_clock::now();
    pmbasis(basis,fitted,train,degrees);
    if (!is_row_polmatform(ORD_WEAK_POPOV,basis,shift))
        throw std::runtime_error("approximant basis failed weak Popov check");
    VecLong checked;
    row_degree(checked,basis,shift);
    if (checked!=degrees || std::accumulate(degrees.begin(),degrees.end(),0L)!=train+1)
        throw std::runtime_error("approximant determinant index mismatch");
    std::cout<<"ODE prime="<<zz_p::modulus()<<" n_degree<="<<degree<<" train="<<train
             <<" min_order="<<*std::min_element(degrees.begin(),degrees.end())
             <<" reduction_seconds="<<std::chrono::duration<double>(
                      std::chrono::steady_clock::now()-start).count()<<std::endl;
    std::ofstream output(output_path);
    if (!output) throw std::runtime_error("could not open candidates file");
    long survivors=0;
    for (long i=0;i<columns;++i) {
        // A small band beyond the training prefix cheaply rejects noise.
        bool valid=true;
        for (long n=train;n<std::min(count,train+8) && valid;++n) {
            zz_p residue=coeff(basis[i][last],n);
            for (long j=0;j<=degree;++j)
                for (long k=0;k<=std::min(n,deg(basis[i][j]));++k)
                    residue+=coeff(basis[i][j],k)*coeff(full[j][0],n-k);
            valid=IsZero(residue);
        }
        if (!valid && !verify) continue;
        zz_pX residual, tmp;
        const long precision=valid?count:train;
        trunc(residual,basis[i][last],precision);
        for (long j=0;j<=degree;++j) {
            MulTrunc(tmp,basis[i][j],valid?full[j][0]:fitted[j][0],precision);
            add(residual,residual,tmp);
        }
        if (verify && !IsZero(trunc(residual,train)))
            throw std::runtime_error("training series residual is nonzero");
        if (!valid || !IsZero(residual)) continue;
        ++survivors;
        long r=-1;
        for (long j=0;j<=degree;++j) r=std::max(r,deg(basis[i][j]));
        if (r<0) throw std::runtime_error("empty homogeneous recurrence");
        output<<"p "<<zz_p::modulus()<<" shift_order "<<r<<" valid_from "
              <<std::max(4L,deg(basis[i][last])-r+5)<<" row "<<i<<"\n";
        for (long j=0;j<=r;++j) {
            zz_pX pol, linear;
            SetCoeff(linear,0,j-4); SetCoeff(linear,1);
            for (long k=degree;k>=0;--k)
                pol=pol*linear+coeff(basis[i][k],r-j);
            output<<j;
            for (long k=0;k<=deg(pol);++k) output<<" "<<rep(coeff(pol,k));
            output<<"\n";
        }
    }
    std::cout<<"holdout_coefficients="<<count-train<<" surviving_basis_rows="<<survivors
             <<" training_basis_verified="<<verify<<" total_seconds="
             <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
             <<std::endl;
    return 0;
}

int main(int argc, char** argv) {
    if (argc < 6 || argc > 8) {
        std::cerr << "usage: guess_sequence_pml PRIME ORDER_OR_DEGREE TRAIN INPUT.txt OUTPUT.txt [ode] [verify]\n";
        return 2;
    }
    const long p = std::stol(argv[1]), order = std::stol(argv[2]), train = std::stol(argv[3]);
    bool verify=false, ode=false;
    for (int i=6;i<argc;++i) {
        if (std::string(argv[i])=="verify") verify=true;
        else if (std::string(argv[i])=="ode") ode=true;
        else throw std::invalid_argument("expected ode or verify");
    }
    const long first = 4, width = order+1;
    if (p <= 4 || !ProbPrime(to_ZZ(p)) || order < 0 || train < 1 || train >= p)
        throw std::invalid_argument("bad prime, order or number of interpolation points");
    zz_p::init(p);
    std::ifstream source(argv[4]);
    if (!source) throw std::runtime_error("could not open terms file");
    std::vector<long> terms;
    long index, term;
    while (source >> index >> term) {
        if (index != long(terms.size()) || term < 0 || term >= p)
            throw std::runtime_error("expected consecutive canonical residues starting at zero");
        terms.push_back(term);
    }
    if (!source.eof() || long(terms.size()) <= first+train+order)
        throw std::runtime_error("malformed file or no holdout available");
    if (ode) return guess_differential(terms,order,train,argv[5],verify);
    Vec<Mat<zz_p>> samples;
    Vec<zz_p> points;
    samples.SetLength(train);
    points.SetLength(train);
    long constraints = 0;
    for (long i=0; i<train; ++i) {
        points[i] = to_zz_p(first+i);
        samples[i].SetDims(width,1);
        bool nonzero=false;
        for (long j=0; j<width; ++j) {
            samples[i][j][0] = to_zz_p(terms[first+i+j]);
            if (terms[first+i+j]) nonzero=true;
        }
        constraints += nonzero;
    }
    const auto start = std::chrono::steady_clock::now();
    Mat<zz_pX> basis;
    VecLong degrees(width,0);
    pmbasis(basis,samples,points,degrees,0,train);
    samples.kill();
    if (!is_row_polmatform(ORD_WEAK_POPOV,basis,VecLong(width,0)))
        throw std::runtime_error("output basis is not ordered weak Popov");
    VecLong checked;
    row_degree(checked,basis,VecLong(width,0));
    if (checked != degrees || std::accumulate(degrees.begin(),degrees.end(),0L) != constraints)
        throw std::runtime_error("determinantal index mismatch");
    const long lo = *std::min_element(degrees.begin(),degrees.end());
    const long hi = *std::max_element(degrees.begin(),degrees.end());
    std::cout << "p=" << p << " order<=" << order << " train=" << train
              << " min_degree=" << lo << " max_degree=" << hi
              << " degrees=";
    for (long d: degrees) std::cout << d << ",";
    std::cout << " reduction_seconds=" << std::chrono::duration<double>(
                      std::chrono::steady_clock::now()-start).count() << std::endl;
    if (verify) {
        // Certify that every basis row belongs to the interpolation module.
        // Reduce the degree modulo each point, keeping a single row of values.
        zz_pX_Multipoint_General evaluator(points);
        Vec<zz_p> values, residual;
        residual.SetLength(train);
        for (long i=0; i<width; ++i) {
            clear(residual);
            for (long j=0; j<width; ++j) {
                evaluator.evaluate(values,basis[i][j]);
                for (long k=0; k<train; ++k)
                    residual[k] += values[k]*to_zz_p(terms[first+k+j]);
            }
            if (!IsZero(residual)) throw std::runtime_error("training residual nonzero");
        }
        std::cout << "basis_checked_at_all_training_points\n";
    }
    std::ofstream output(argv[5]);
    if (!output) throw std::runtime_error("could not open candidates file");
    long survivors=0;
    for (long i=0; i<width; ++i) {
        bool valid=true;
        for (long n=first+train; n+order<long(terms.size()) && valid; ++n) {
            zz_p residual;
            for (long j=0;j<width;++j)
                residual += eval(basis[i][j],to_zz_p(n))*to_zz_p(terms[n+j]);
            valid=IsZero(residual);
        }
        if (valid) {
            ++survivors;
            output << "p " << p << " degree " << degrees[i] << " row " << i << "\n";
            for (long j=0;j<width;++j) {
                output << j;
                for (long k=0;k<=deg(basis[i][j]);++k)
                    output << " " << rep(coeff(basis[i][j],k));
                output << "\n";
            }
        }
    }
    std::cout << "holdout_rows=" << long(terms.size())-first-train-order
              << " surviving_basis_rows=" << survivors << " total_seconds="
              << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
              << std::endl;
}
