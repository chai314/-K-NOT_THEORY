import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def frame(v):
    a=np.array([1.,0,0]) if abs(v[0])<.9 else np.array([0,1.,0])
    e1=np.cross(v,a); e1/=np.linalg.norm(e1); return e1,np.cross(v,e1)
def diagram(comps,v):
    e1,e2=frame(v)
    P=[];Q=[];comp=[];th=[];rot=[]
    for c,X in enumerate(comps):
        A=X@np.stack([e1,e2,v]).T; B=np.roll(A,-1,0); d=(B-A)[:,:2]
        ang=np.arctan2(d[:,1],d[:,0])/np.pi
        t=(np.diff(np.append(ang,ang[0]))+1)%2-1
        th.append(ang[0]+np.concatenate([[0],np.cumsum(t[:-1])])); rot.append(t.sum())
        P.append(A);Q.append(B);comp+= [c]*len(X)
    P=np.vstack(P);Q=np.vstack(Q);th=np.concatenate(th);comp=np.array(comp)
    d=Q-P
    w=P[None,:,:2]-P[:,None,:2]
    cr=lambda a,b:a[...,0]*b[...,1]-a[...,1]*b[...,0]
    den=cr(d[:,None,:2],d[None,:,:2])
    with np.errstate(divide='ignore',invalid='ignore'):
        s=cr(w,d[None,:,:2])/den; u=cr(w,d[:,None,:2])/den
    I,J=np.nonzero(np.triu((s>=0)&(s<1)&(u>=0)&(u<1),2))
    cross=[]
    for i,j in zip(I,J):
        a,b=s[i,j],u[i,j]
        zi=P[i,2]+a*d[i,2]; zj=P[j,2]+b*d[j,2]
        pi,pj=(i+a,j+b)
        if comp[i]==comp[j] and (j-i)%len(comps[comp[i]]) in (1,len(comps[comp[i]])-1): continue
        cross.append(((pi,i),(pj,j)) if zi>zj else ((pj,j),(pi,i)))  # (over,under)
    return cross,th,comp,rot
def lp_value(comps,v,ret=False):
    cross,th,comp,rot=diagram(comps,v)
    nodes=[[] for _ in comps]; k=0; ov=[]; un=[]
    seg=[]
    for o,u in cross:
        for p,i in (o,u): nodes[comp[i]].append((p,len(seg))); seg.append(i)
    seg=np.array(seg,int); n=len(seg)
    total=0; flows=[]
    if n==0: return sum(abs(r) for r in rot),0
    out=0
    for sg in (1,-1):
        rows=[];cols=[];val=[];b=[];r=0; extra=0; ne=0
        for c,N in enumerate(nodes):
            if not N: extra+=abs(rot[c]); continue
            N=[q for _,q in sorted(N)]
            for a,q in enumerate(N):
                nx=N[(a+1)%len(N)]
                Th=sg*(th[seg[nx]]-th[seg[q]]+(rot[c] if a==len(N)-1 else 0))
                for s_ in (1,-1):   # s_*(k_nx-k_q-Th) <= e
                    rows+=[r,r,r];cols+=[nx,q,n+ne];val+=[s_,-s_,-1];b.append(s_*Th);r+=1
                ne+=1
        for m in range(len(cross)):
            o,u=2*m,2*m+1
            delta=(sg*(th[seg[o]]-th[seg[u]]))%1
            rows+=[r,r];cols+=[u,o];val+=[1,-1];b.append(-delta);r+=1
        A=coo_matrix((val,(rows,cols)),shape=(r,n+ne)).tocsr()
        res=linprog(np.r_[np.zeros(n),np.ones(ne)],A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(0,None)]*ne,method='highs')
        out+=res.fun+extra
    return out/2,len(cross)
def old_value(comps,v):
    tot=0
    for X in comps:
        e1,e2=frame(v); d=np.roll(X,-1,0)-X
        ang=np.arctan2(d@e2,d@e1)/np.pi
        t=(np.diff(np.append(ang,ang[0]))+1)%2-1
        dz=d@v; dz=(dz+np.roll(dz,-1))/2
        tot+=np.maximum(abs(dz)/2,abs(t)).sum()
    return tot
