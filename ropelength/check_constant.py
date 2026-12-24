"""Upper bound for the constant c of ropelength.tex:
   c = (2/pi) * int_0^1 int_0^{pi/2} max( a/2, cos(b)/(pi*sqrt(1-a^2)) ) db da.
The integrand increases with a and decreases with b. So its value at one corner of a grid cell is an upper bound on the cell.
Grid: a_i = 1-(1-i/N)^4 for i < N (finer near a = 1), b_j = j*pi/(2M).
On the last piece [a_{N-1},1] the maximum is replaced by the sum of the two terms, which has an explicit integral."""
from math import pi, sqrt, cos, asin, fsum
N, M = 6000, 4000
a = [1-(1-i/N)**4 for i in range(N)]
C = [cos(pi/2*j/M) for j in range(M+1)]
def mean(x, c):                                  # mean over b of the maximum at a = x, with the given sample of cos(b)
    B, h = 1/(pi*sqrt(1-x*x)), x/2
    return fsum(max(h, B*y) for y in c)/M
up = fsum(mean(a[i], C[:-1])*(a[i]-a[i-1]) for i in range(1, N))
lo = fsum(mean(a[i-1], C[1:])*(a[i]-a[i-1]) for i in range(1, N))
A = a[-1]; up += (1-A*A)/4 + 2/pi**2*(pi/2-asin(A))
print('%.5f <= c <= %.5f ;  1/c >= %.4f' % (lo, up, 1/up))
assert up < 0.3703 < 1/2.7
