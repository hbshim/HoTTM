# Morphisms in the iso-comma diagram

Write $x=(h,e,\theta)$ and $y=(h',e',\theta')$. A morphism contains $v$, $q$ and the commuting equality. For groupoids the horizontal arrows are invertible. HoTTM states additional cell hypotheses for groupoid laws; the ordinary categorical 2-fibre-product theorem has different coherence assumptions. [Stacks Project, §4.31](https://stacks.math.columbia.edu/tag/003O)

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}
U(h) \arrow[r,"\theta"] \arrow[d,"U(v)"'] & F(e) \arrow[d,"F(q)"] \\
U(h') \arrow[r,"\theta'"'] & F(e')
\end{tikzcd}
\end{document}
```
