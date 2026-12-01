import mpmath as mp, random
mp.mp.dps=40
for trial in range(3):
    w=[mp.mpc(random.random()+.3,random.random()) for _ in range(3)]; w.append(1/(w[0]*w[1]*w[2]))
    A=sum(w); E=sum(w[i]*w[j] for i in range(4) for j in range(i+1,4)); F=sum(w[i]*w[j]*w[k] for i in range(4) for j in range(i+1,4) for k in range(j+1,4))
    lam=mp.polyroots([1,0,-E,-2*F,-3],maxsteps=200,extraprec=200)
    b=[(A*l**2+2*E*l+3*F+4/l)/(4*l**3-2*E*l-2*F) for l in lam]
    Vw2=mp.fprod([(w[i]-w[j])**2 for i in range(4) for j in range(i+1,4)])
    Dp=mp.fprod([(lam[i]-lam[j])**2 for i in range(4) for j in range(i+1,4)])
    print(mp.nstr(mp.fprod(b)*Dp/Vw2,15))
