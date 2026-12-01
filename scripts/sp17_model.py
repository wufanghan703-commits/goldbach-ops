import numpy as np, json, sys, io, time
from scipy.optimize import minimize

S_BID = 4.67553009360455095163411127048315
BID = [
 (0.5, 0.5, 0.0), (1.5, 0.5, 0.0), (0.5, 1.5, 0.0),
 (0.5, 4.17553009360455095163411127048315, 0.0),
 (4.17553009360455095163411127048315, 0.5, 0.0),
 (3.17553009360455095163411127048315, 0.5, 0.0),
 (4.17553009360455095163411127048315, 1.5, 0.0),
 (4.17553009360455095163411127048315, 4.17553009360455095163411127048315, 0.0),
 (0.704202155657517559645746651343997812590700286048301929926590700706982545702109487093131330739452136, 2.704202155657517559645746651343997812590700286048301929926590700706982545702109487093131330739452136, 39.8049589797677950558662536965423),
 (1.436043493998224813380209437748061334294077293365813938673540518961878200242930440370352971724437991, 3.388043433263362920859622817779862583898521371134777296278144976183998309373091587177250151582975838, 39.8049589797677950558662536965423),
 (1.556737163170879173817180031492849920705173965167346570355818273428355620179902358018913836851530121, 2.112935871840351885661604655134144693495127580608656864506541918188308404683076020465416345672264817, 39.8049589797677950558662536965423),
 (2.288578501511586427551642817896913442408550972484858579102768091683251274720723311296135477836515975, 2.796777149446197246875480821570009583188999115566252187653859611157982597804732400164284749515948476, 39.8049589797677950558662536965423),
 (2.295286446181523357932174209452486586623518097423551302209241880822477137558363517648275334382656466, 1.426683547666739311837429523059592652712408590241572193271050124562594331260829875676918420736657149, 39.8049589797677950558662536965423),
 (3.02712778452223061166663699585655010832689510474106331095619169907737279209918447092549697536764232, 2.110524825272584673051305689495457542406280125199167516418367817532268524382486255375786824580340807, 39.8049589797677950558662536965423),
 (2.34732482651028509718122846547049, 4.17553009360455095163411127048315, 0.0),
 (3.245073712656966072733781294354266176362451474502452818059475419612319714428177390503560205798763586, 3.372493861493853527556343964397081540705817157586421125973840725623997186455186364906290553080498509, 53.3762136165534106798140566452702),
 (4.17553009360455095163411127048315, 2.61346013251256404552110105703834, 0.0),
]
N = 17
cx0 = np.array([p[0] for p in BID]); cy0 = np.array([p[1] for p in BID])
th0 = np.radians(np.array([p[2] for p in BID]))
IU = np.triu_indices(N, 1)

def model(th, cx, cy, s):
    a = np.cos(th); b = np.sin(th)
    U = np.stack([a, b], 1)          # (N,2)
    V = np.stack([-b, a], 1)
    W = np.stack([U, V], 1)          # (N,2,2) square, axis, dim
    r = (np.abs(a) + np.abs(b)) / 2.0
    con = np.concatenate([
        r - cx, cx + r - s, r - cy, cy + r - s])
    # projections: proj[i,j,k] = W[i,k] . (c_i - c_j)
    D = np.stack([cx[:,None] - cx[None,:], cy[:,None] - cy[None,:]], 2)   # (N,N,2)
    pj = np.einsum('nkd,njd->nkj', W, D)                                   # (N,2,N)
    UW = np.einsum('nkd,md->nkm', W, U)                                    # (N,2,N)
    VW = np.einsum('nkd,md->nkm', W, V)
    rho = (np.abs(UW) + np.abs(VW)) / 2.0                                  # (N,2,N): radius of square m in axis W[i,k]
    gap = np.abs(pj) - rho - rho.transpose(0,1,2) * 0                      # placeholder
    # gap[i,k,j] = |W[i,k].(c_i-c_j)| - rho[i,k,i] - rho[i,k,j]
    gi = np.diagonal(rho, axis1=0, axis2=2).T                              # (N,2) -> need rho[i,k,i]
    rho_i = np.einsum('nkn->nk', rho)
    gap = np.abs(pj) - rho_i[:,:,None] - rho
    sep = np.maximum(gap.max(axis=1), gap.max(axis=1).T)                   # (N,N) symmetric
    pair = sep[IU]
    return con, pair

def viol(th, cx, cy, s):
    con, pair = model(th, cx, cy, s)
    return np.maximum(0, con), np.maximum(0, -pair)

def make_obj(s, M=2e3):
    def f(z):
        th = z[:N]; cx = z[N:2*N]; cy = z[2*N:]
        cv, pv = viol(th, cx, cy, s)
        return cv @ cv + pv @ pv
    return f

def feasibility(s, th, cx, cy, M=2e3, iters=3000):
    z0 = np.concatenate([th, cx, cy])
    res = minimize(make_obj(s, M), z0, method='L-BFGS-B',
                   options=dict(maxiter=iters, maxfun=iters*3, ftol=1e-16, gtol=1e-14))
    th1 = res.x[:N]; cx1 = res.x[N:2*N]; cy1 = res.x[2*N:]
    cv, pv = viol(th1, cx1, cy1, s)
    return float(np.max(cv)), float(np.max(pv)), th1, cx1, cy1, res

if __name__ == '__main__':
    out = io.open('sp17_report.txt', 'w', encoding='utf-8')
    def P(*a):
        line = ' '.join(str(x) for x in a)
        print(line); out.write(line + '\n'); out.flush()
    P('start: check Bidwell at its own side', S_BID)
    cmax, pmax, th1, cx1, cy1, _ = feasibility(S_BID, th0, cx0, cy0)
    P('  bidwell self-check: max containment viol %.3e  max pair viol %.3e' % (cmax, pmax))
    for s in [4.6755, 4.67545, 4.6754, 4.6753, 4.6750]:
        t0 = time.time()
        cmax, pmax, th1, cx1, cy1, res = feasibility(s, th0, cx0, cy0, iters=1500)
        P('s=%.6f  contain=%.3e pair=%.3e  (%.1fs, nit=%d)' % (s, cmax, pmax, time.time()-t0, res.nit))
    out.close()
