# PC-90050: monotonicity of the annular van der Pauw response

The frozen goal is the non-strict comparison $F(a_2)\le F(a_1)$ for
$0<a_1<a_2<1$ and $0<u_1<u_2<u_3<1$. Here $F$ is `VanDerPauw.response`.
The proof compares finite products before taking limits. It does not use
numerical estimates or assume a sign for the derivative of either weight.

## 1. Products and interpolation

Write $s_t=\cos(2\pi t)$, $d(b)=2b/(1+b^2)$ and

$$G(a,t)=\sin(\pi t)\prod_{n\ge0}(1-d(a^{2n+2})s_t).$$

For a finite list or summable sequence of coefficients $0<c_i<1$, put

$$P(s)=\prod_i(1+c_i s),\qquad Q(s)=P(-s),\qquad
 D(l,r)=P(r)Q(l)-P(l)Q(r).$$

This determinant order gives $D(l,r)>0$ for $-1\le l<r\le1$ and a
nonempty list: $P$ is positive and increasing, $Q$ positive and decreasing.
For an infinite sequence, the summable series of real logarithms gives
positivity and strict increase of $P$ by termwise comparison.

At $l<m<r$ write $Tf=f(m)-Lf(l)-Rf(r)$, where $TP=TQ=0$.
Solving the two equations gives

$$L=D(m,r)/D(l,r),\quad R=D(l,m)/D(l,r),\quad S(P)=L+R.$$

If $T\widetilde P,T\widetilde Q\le0$ for a second such pair, then
$S(\widetilde P)\le L+R$. Indeed, multiply the two inequalities by
$\widetilde Q(l)-\widetilde Q(r)$ and $\widetilde P(r)-\widetilde P(l)$,
respectively, and add. Both endpoint coefficients become $\widetilde D(l,r)$.

## 2. Replacing one coefficient

Factor $P=f p$ with $p(s)=1+cs$, and put $g=Q/f$. The function $g$ is
positive, decreasing and convex: its factors are $1-c_i s$ and, for the
remaining indices, $(1+c_i s)^{-1}$. The product of two positive decreasing
convex functions is convex. To see this directly, bound each at an interior
point by its chord and multiply; the difference between the chord of the
product and the product of the chords is
$t(1-t)(f_1(l)-f_1(r))(f_2(l)-f_2(r))\ge0$ for $0\le t\le1$.

Eliminating $T(fp)=T(fg)=0$ gives the identity

$$[p(r)g(l)-p(l)g(r)]Tf
=c f(m)[(r-m)g(l)+(m-l)g(r)-(r-l)g(m)].$$

The bracket on the left is positive and that on the right is nonnegative.
Thus $Tf\ge0$. Increasing $c$ to $c'$ gives
$\widetilde P=(c'/c)P+(1-c'/c)f$, hence $T\widetilde P\le0$.
Reflecting the nodes to $(-r,-m,-l)$ exchanges the weights and proves
$T\widetilde Q\le0$. Therefore increasing one coefficient cannot increase
the score. Induction compares any two finite lists ordered coordinatewise.

Now take $c_n=d(\sqrt a\,a^n)$, $n\ge0$. These coefficients increase with
$a$ because $d(v)-d(u)=2(v-u)(1-uv)/((1+u^2)(1+v^2))$. They are bounded
by $2\sqrt a\,a^n$. Partial products converge at all six signed nodes;
the limiting determinant is positive. Taking limits proves that $S(P)$
is nonincreasing in $a$.

## 3. The addition formula

We prove $D(s_x,s_y)=K(a)G(a,x+y)G(a,x-y)$ with $K(a)\ne0$.
For $0<q<1$, $z\ne0$, put

$$W_q(z)=\prod_{n\ge0}(1-q^n z),\quad
 J(z)=(z+z^{-1})/2,\quad E_q(z)=W_q(qz)W_q(q/z),\quad
 \theta_q(z)=(1-z)E_q(z).$$

Geometric bounds give locally uniform convergence for $W_q$ and $P$ on
complex disks, hence both are entire. Splitting off the first factor gives
$\theta_q(z)=W_q(z)W_q(q/z)$ and $\theta_q(qz)=-\theta_q(z)/z$.
The normalization used in the formalization is

$$W_q(bz)W_q(b/z)=W_{q^2}(-b^2)\prod_{n\ge0}(1-d(bq^n)J(z)).$$

This follows factor by factor. At $q=a,b=\sqrt a$ the left side is
$\theta_a(\sqrt a\,z)$. Applying the shift twice shows that $Q(J(z))$,
and by $z\mapsto-z$ also $P(J(z))$, acquire the multiplier $1/(a^2z^2)$
under $z\mapsto a^2z$.

Fix $|v|=1$ and let $N(s)=D(s,J(v))$. The same multiplier holds for

$$H(z)=(J(z)-J(v))E_{a^2}(zv)E_{a^2}(z/v)
=\frac{\theta_{a^2}(zv)\theta_{a^2}(z/v)}{2z}.$$

On $a^2<|z|<a^{-2}$ both $E$ factors are nonzero, since the arguments of
each $W$ have modulus below one. Use the entire divided difference of $N$
at $J(v)$, evaluated at $J(z)$, divided by these two $E$ factors. This
defines a holomorphic function $B$ with $N(J(z))=B(z)H(z)$ even at a
double zero. If both $z$ and $a^2z$ are in the annulus then $|z|>1$,
so $H(z)\ne0$ and cancellation gives $B(a^2z)=B(z)$.

The maximum of $|B|$ on $a\le|z|\le a^{-1}$ is a local maximum in the
open annulus: a point outside the closed band can be shifted into it by
one multiplication or division by $a^2$. Thus $B$ is locally constant.
Composing $N(J(z))$ and $H(z)$ with the exponential and applying the
identity theorem gives $N(J(z))=C(v)H(z)$ for every nonzero $z$.

Set $z=e^{2\pi i x},v=e^{2\pi i y}$. The cosine difference supplies
$-2\sin(\pi(x+y))\sin(\pi(x-y))$. Normalization at $q=b=a^2$ supplies
exactly the remaining factors of the two $G$ products. Taking real parts
gives a real scalar for each $y$. Swapping $x,y$ negates both sides, so
the scalars agree whenever $s_x\ne s_y$; the determinant is then nonzero.
The two reference angles $0,1/2$ connect all angles and give a nonzero
common scalar.

## 4. Returning to the response

Set $x=(u_3+u_2-u_1)/2$, $y=(u_3-u_2+u_1)/2$, $z=(u_1+u_2-u_3)/2$.
The sums and differences of the ordered pairs $(x,y),(y,z),(x,z)$ are
$(u_3,u_2-u_1),(u_1,u_3-u_2),(u_2,u_3-u_1)$, respectively. All lie in
$(0,1)$, so the cosine difference identity gives $s_x<s_y<s_z$.
At these nodes the common scalar cancels in the score and yields

$$S(P)=\frac{G(a,u_3)G(a,u_2-u_1)+G(a,u_1)G(a,u_3-u_2)}
 {G(a,u_2)G(a,u_3-u_1)}=F(a).$$

Section 2 therefore proves exactly the frozen inequality.
