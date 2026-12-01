#!/usr/bin/env python3
"""Exact proof certificate for the A215570 order-three recurrence.
Requires Python 3 and SymPy. Coefficients below are derived Gosper certificates,
not guessed sequence data. See a215570_proof.md for the counting derivation,
the finite-support extension and the endpoint argument valid for every n>=4.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial as fact, comb
import sympy as s

CERTIFICATES = [[[7, 5, 4160], [7, 4, 46272], [7, 3, 202304], [7, 2, 434496], [7, 1, 458624], [7, 0, 190464], [6, 6, -1040], [6, 5, 27952], [6, 4, 356432], [6, 3, 1555472], [6, 2, 3262656], [6, 1, 3354048], [6, 0, 1359360], [5, 7, -40040], [5, 6, -726168], [5, 5, -5279960], [5, 4, -20556344], [5, 3, -47061280], [5, 2, -63933232], [5, 1, -47895712], [5, 0, -15262464], [4, 8, 45760], [4, 7, 985052], [4, 6, 8778384], [4, 5, 43970184], [4, 4, 137125264], [4, 3, 272543692], [4, 2, 335291296], [4, 1, 232071888], [4, 0, 68906880], [3, 9, 106210], [3, 8, 1426432], [3, 7, 6071164], [3, 6, -4684092], [3, 5, -138832682], [3, 4, -575966564], [3, 3, -1219670180], [3, 2, -1464131168], [3, 1, -947981776], [3, 0, -257888064], [2, 10, -184925], [2, 9, -2794815], [2, 8, -14590254], [2, 7, -8537062], [2, 6, 254012895], [2, 5, 1371965109], [2, 4, 3648010236], [2, 3, 5766821344], [2, 2, 5503253744], [2, 1, 2937401808], [2, 0, 675037440], [1, 11, 45500], [1, 10, 252275], [1, 9, -6380785], [1, 8, -99362722], [1, 7, -666471818], [1, 6, -2665251333], [1, 5, -6962703417], [1, 4, -12233606044], [1, 3, -14378252984], [1, 2, -10857624816], [1, 1, -4766446800], [1, 0, -924785856], [0, 12, 24375], [0, 11, 783000], [0, 10, 11037325], [0, 9, 91109090], [0, 8, 493063169], [0, 7, 1848769940], [0, 6, 4934641403], [0, 5, 9459609218], [0, 4, 12937560016], [0, 3, 12319331280], [0, 2, 7756188912], [0, 1, 2899949472], [0, 0, 487036800]], [[5, 5, 4160], [5, 4, 46272], [5, 3, 202304], [5, 2, 434496], [5, 1, 458624], [5, 0, 190464], [4, 6, 7280], [4, 5, 124656], [4, 4, 805232], [4, 3, 2609872], [4, 2, 4563936], [4, 1, 4127744], [4, 0, 1518080], [3, 7, -29640], [3, 6, -502848], [3, 5, -3555744], [3, 4, -13870992], [3, 3, -32613528], [3, 2, -46360304], [3, 1, -36764224], [3, 0, -12460160], [2, 8, -20800], [2, 7, -224340], [2, 6, -374744], [2, 5, 5608176], [2, 4, 38721568], [2, 3, 113543060], [2, 2, 177182440], [2, 1, 143919040], [2, 0, 47954560], [1, 9, 94250], [1, 8, 1426650], [1, 7, 8163840], [1, 6, 17490838], [1, 5, -25816276], [1, 4, -239291720], [1, 3, -605305854], [1, 2, -788128920], [1, 1, -536283624], [1, 0, -151358944], [0, 10, 24375], [0, 9, 709875], [0, 8, 8789075], [0, 7, 61830540], [0, 6, 275958309], [0, 5, 820475899], [0, 4, 1650814433], [0, 3, 2223924222], [0, 2, 1922453144], [0, 1, 963879728], [0, 0, 213010560]]]
n,j=s.symbols('n j')
P=[-2*(n+1)*(n+2)*(65*n**3+593*n**2+1772*n+1740),
   2015*n**5+24428*n**4+114387*n**3+258294*n**2+281088*n+118368,
   -4*(910*n**5+11032*n**4+52047*n**3+119686*n**2+134365*n+58980),
   3*(3*n+8)*(3*n+10)*(65*n**3+398*n**2+781*n+496)]
W=[sum(s.Integer(c)*j**a*n**b for a,b,c in rows) for rows in CERTIFICATES]
D=9*(3*n+2)*(3*n+4)*(3*n+5)*(3*n+7)
J=(2*j-n-1)*(2*j-n-2)*(2*j-n-3)
R=[-4*j*(j-2*n-1)*(2*j-2*n-1)*W[0]/(D*(j-n)*(j-n-1)*(j-n-2)*J),
   -4*j*(2*j-4*n-3)*W[1]/(D*J)]

def next_n(m,alpha):
    return 4*(m+2)*(2*m-2*j+1)*(2*m+alpha-j+1)*(2*m+alpha-j+2)/(3*(3*m+2)*(3*m+4)*(m-2*j+1)*(m+alpha-j))

def next_j(alpha):
    return -(n-2*j)*(n-2*j-1)*(n+alpha-j-1)/(2*(j+1)*(2*n-2*j-1)*(2*n+alpha-j))

def generalized_binomial(x,k):
    ans=Q(1)
    for r in range(k):ans*=Q(x-r,r+1)
    return ans

def summand(N,k,alpha):
    if k<0 or 2*k>N:return Q(0)
    pref=Q(2**(N+1)*(-1)**k*fact(N)*fact(N+1)**2*fact(2*N-2*k),
           fact(3*N+1)*fact(k)*fact(N-k)*fact(N-2*k))
    return pref*generalized_binomial(2*N+alpha-k,N+1)

def normalized(N):
    return sum(summand(N,k,Q(1,2))-summand(N,k,Q(0)) for k in range(N//2+1))

def sequence(N):
    value=normalized(N)*Q(fact(5*N),fact(N)**3*fact(N+1)**2)
    assert value.denominator==1
    return value.numerator

@lru_cache(None)
def nonzero_walk_count(rem):
    if not any(rem):return 1
    steps=(-2,-1,1,2)
    # Current altitude is minus the sum of the remaining steps.
    h=-sum(a*b for a,b in zip(rem,steps))
    ans=0
    for k,step in enumerate(steps):
        if rem[k] and h+step>=0:
            r=list(rem);r[k]-=1
            ans+=nonzero_walk_count(tuple(r))
    return ans

def boundary_term(N,k,index):
    # This factorial form removes every pole of R*T at the finite support edge.
    if k==0 or N-2*k+3<0:return Q(0)
    d=9*(3*N+2)*(3*N+4)*(3*N+5)*(3*N+7)
    w=int(W[index].subs({n:N,j:k}))
    if index==0:
        return Q(-2**(N+3)*(-1)**k*fact(N)*fact(N+1)*fact(2*N+1-2*k)*fact(2*N+1-k)*w,
                 d*fact(3*N+1)*fact(k-1)*fact(N-k)*fact(N-k+2)*fact(N-2*k+3))
    rising=Q(1)
    for z in range(N+2):rising*=Q(N,1)+Q(1,2)-k+z
    return Q(-2**(N+4)*(-1)**k*fact(N)*fact(N+1)*fact(2*N-2*k)*w,
             d*fact(3*N+1)*fact(k-1)*fact(N-k)*fact(N-2*k+3))*rising

def verify_original_operator():
    # These four factored coefficients are the original degree-15 OEIS operator.
    b1=s.prod(5*n+r for r in range(1,5))
    b2=s.prod(5*n+r for r in range(6,10))
    b3=s.prod(5*n+r for r in range(11,15))
    original=[
        -250*b1*b2*b3*(65*n**3+593*n**2+1772*n+1740),
        25*(n+1)*(n+2)*b2*b3*(2015*n**5+24428*n**4+114387*n**3+258294*n**2+281088*n+118368),
        -20*(n+1)*(n+2)**3*(n+3)**2*b3*(910*n**5+11032*n**4+52047*n**3+119686*n**2+134365*n+58980),
        3*(n+1)*(n+2)**3*(n+3)**4*(n+4)**2*(3*n+8)*(3*n+10)*(65*n**3+398*n**2+781*n+496)]
    # h_n = n!^3 (n+1)!^2/(5n)!; u_n=h_n*a_n.
    ratios=[s.Integer(1)]
    for k in range(3):
        m=n+k
        ratios.append(ratios[-1]*(m+1)**3*(m+2)**2/s.prod(5*m+r for r in range(1,6)))
    scale=s.cancel(original[0]/P[0])
    for k in range(4):
        assert s.cancel(original[k]-scale*P[k]*ratios[k])==0
    print('PASS: normalized operator equals the exact original degree-15 operator after scaling.')

def main():
    verify_original_operator()
    for index,alpha in enumerate([s.Integer(0),s.Rational(1,2)]):
        ratio=1;H=0
        for shift in range(4):
            H+=P[shift]*ratio
            ratio*=next_n(n+shift,alpha)
        residual=next_j(alpha)*R[index].subs(j,j+1)-R[index]-H
        assert s.cancel(residual)==0
    print('PASS: both rational Gosper identities vanish identically in Q(n,j).')
    # All n>=4 follow by the endpoint proof; check the four exceptional indices.
    for N in range(4):
        assert sum(int(P[k].subs(n,N))*normalized(N+k) for k in range(4))==0
    print('PASS: all four exceptional initial recurrence indices n=0,1,2,3.')
    # Check the pole-free boundary formulas at and around both support endpoints.
    for N in range(4,9):
        top=(N+3)//2
        for index,alpha in enumerate([Q(0),Q(1,2)]):
            assert boundary_term(N,0,index)==boundary_term(N,top+1,index)==0
            for k in range(top+1):
                left=sum(int(P[r].subs(n,N))*summand(N+r,k,alpha) for r in range(4))
                right=boundary_term(N,k+1,index)-boundary_term(N,k,index)
                assert left==right,(N,k,index,left,right)
    print('PASS: pole-free endpoint formulas and finite-support telescoping.')
    for N in range(7):
        assert sequence(N)==comb(5*N,N)*nonzero_walk_count((N,)*4)
    print('PASS: independent definition-based excursion DP for n=0..6.')
    print('A215570(0..12):',[sequence(N) for N in range(13)])
    print('The conjectured order-three recurrence is proved for every n>=0.')

if __name__=='__main__':main()
