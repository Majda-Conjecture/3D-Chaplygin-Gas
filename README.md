# A counterexample to the 3D Majda conjecture

**Gao Mu**<sup>1</sup>, **Lu Yu**<sup>2</sup>, **Tao Fei**<sup>3</sup>, and **Yin Huicheng**<sup>4,∗</sup>

| Affiliation | Email |
| --- | --- |
| <sup>1</sup> School of Mathematics, Nanjing University, Nanjing 210009, China | <876117149@qq.com><br><mu_gao@smail.nju.edu.cn> |
| <sup>2</sup> School of Mathematics and Statistics, Shandong University of Technology, Zibo 255049, China | <luyumath@163.com> |
| <sup>3</sup> School of Science, Nanjing University of Posts and Telecommunications, Nanjing 210023, China | <feitao@njupt.edu.cn> |
| <sup>4</sup> School of Mathematical Sciences and IMS, Nanjing Normal University, Nanjing 210023, China | <huicheng@nju.edu.cn><br><05407@njnu.edu.cn> |

<sup>∗</sup> Yin Huicheng is the corresponding author.

> **Working draft.** We have completed a first round of manual revisions to the manuscript. The current draft presents the construction and the estimates in sufficient detail for readers to check the proof step by step. Our own line-by-line verification of the written proof is still in progress.

## Abstract

In his 1984 monograph *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables* (p. 89), A. Majda conjectured that a totally linearly degenerate nonlinear symmetric hyperbolic system in $d$ space dimensions typically admits global smooth solutions for initial data in $H^s(\mathbb{R}^d)$ with $s>d/2+1$, unless the solution itself blows up in finite time. In particular, this conjecture rules out shock formation from smooth initial data.

For positive density, the three-dimensional isentropic Euler equations for a Chaplygin gas with pressure law $p(\rho)=p_0-\rho^{-1}$ form a totally linearly degenerate system. For every $s>5/2$, $\eta>0$, and $0 < \varepsilon\le 1$, we construct smooth initial data with nonzero vorticity such that $(v_{\mathrm{ini}},\rho_{\mathrm{ini}}-1)$ is compactly supported and

```math
\|v_{\mathrm{ini}}\|_{H^s(\mathbb{R}^3)}
+\|\rho_{\mathrm{ini}}-1\|_{H^s(\mathbb{R}^3)} < \varepsilon.
```

The corresponding classical solution develops a singularity at the origin in finite time, with

```math
0 < T_{\max}\le C_{s,\eta}\varepsilon^{-1-\eta},\qquad
\limsup_{t\uparrow T_{\max}}|\mathrm{curl}\,v(t,0)|=\infty.
```

The velocity and density nevertheless extend continuously to $T_{\max}$ in the uniform norm and satisfy

```math
|v(t,x)|\le 1,\qquad \frac{1}{2}\le \rho(t,x)\le \frac{3}{2}
\quad\text{on } [0,T_{\max}]\times\mathbb{R}^3.
```

Thus the first derivatives can blow up in finite time while the solution itself remains bounded. This gives a counterexample to the 3D Majda conjecture.

The key to the proof is to use the shear generated at the origin by each high-frequency oscillation to amplify the vorticity. We construct a right inverse for the linearized equations and then use asymptotic expansions and Newton iteration to correct the approximate solution at each layer to an exact solution.

## Main theorem

Consider the Cauchy problem for the three-dimensional isentropic Euler equations in the absence of external forces,

```math
\begin{cases}
\partial_t\rho+\mathrm{div}(\rho v)=0,\\
\partial_t v+v\cdot\nabla v+\dfrac{1}{\rho}\nabla p(\rho)=0,\\
(v,\rho)|_{t=0}=(v_{\mathrm{ini}},\rho_{\mathrm{ini}}).
\end{cases}
```

Here $x\in\mathbb{R}^3$, $v$ is the velocity, $\rho>0$ is the density, and $p(\rho)=p_0-\rho^{-1}$ with $p_0$ constant. Let $T_{\max}$ denote the maximal time of smooth existence. We equip the space $C_0(\mathbb{R}^3;\mathbb{R}^4)$ of continuous functions vanishing at infinity with the uniform norm.

**Theorem 1.1.** For every $s>5/2$, $\varepsilon>0$, and $\eta>0$, there exist initial data $(v_{\mathrm{ini}},\rho_{\mathrm{ini}})$ satisfying

```math
\begin{gathered}
(v_{\mathrm{ini}},\rho_{\mathrm{ini}}-1)\in C_c^\infty(\mathbb{R}^3;\mathbb{R}^4),\\
\inf_{x\in\mathbb{R}^3}\rho_{\mathrm{ini}}(x)>0,\qquad
\mathrm{curl}\,v_{\mathrm{ini}}\not\equiv 0,\\
\|v_{\mathrm{ini}}\|_{H^s(\mathbb{R}^3)}
+\|\rho_{\mathrm{ini}}-1\|_{H^s(\mathbb{R}^3)} < \varepsilon.
\end{gathered}
```

For these data, the Cauchy problem admits a classical solution $(v,\rho)$ such that

```math
(v,\rho-1)\in C([0,T_{\max});H^s(\mathbb{R}^3;\mathbb{R}^4))\cap C^1([0,T_{\max});H^{s-1}(\mathbb{R}^3;\mathbb{R}^4)).
```

This solution has the following properties.

**(i) Lifespan.** The maximal time of smooth existence satisfies $0 < T_{\max} < \infty$. If $0 < \varepsilon\le 1$, then

```math
T_{\max}\le C_{s,\eta}\varepsilon^{-1-\eta},
```

where $C_{s,\eta}$ depends only on $s$ and $\eta$.

**(ii) Boundedness and continuous extension of the state.** The velocity and density extend continuously to $t=T_{\max}$, with

```math
(v,\rho-1)\in C([0,T_{\max}];C_0(\mathbb{R}^3;\mathbb{R}^4)).
```

Moreover,

```math
\begin{gathered}
\sup_{0\le t\le T_{\max}}\|v(t)\|_{L^\infty(\mathbb{R}^3)}\le 1,\\
\sup_{0\le t\le T_{\max}}\|\rho(t)-1\|_{L^\infty(\mathbb{R}^3)}
\le \frac{1}{2}.
\end{gathered}
```

**(iii) Blowup of the vorticity and the velocity gradient.** The origin is a singular point at the time of first singularity formation, and

```math
\begin{gathered}
\limsup_{t\uparrow T_{\max}}|\mathrm{curl}\,v(t,0)|=\infty,\\
\limsup_{t\uparrow T_{\max}}\|\nabla v(t)\|_{L^\infty(\mathbb{R}^3)}=\infty.
\end{gathered}
```

## Lean formalization

The Lean 4 source files and instructions for reproducing the formal verification will be made available in this repository. We will identify the precise results covered by the formalization and their counterparts in the manuscript.

## Declaration on the use of artificial intelligence

We made use of GPT-6.0 Astra (OpenAI) in Chat mode to develop the mathematical arguments and derive the estimates. We subsequently used GPT-6.1 Sol, GPT-6.2 Sol, GPT-6.0 Astra and GPT-6.2 Astra (OpenAI) to revise the mathematical arguments, refine the exposition, and construct the formal proofs in Lean 4.

The authors take responsibility for the contents of the manuscript. We welcome comments on the proof and on the correspondence between the mathematical and formal statements.
