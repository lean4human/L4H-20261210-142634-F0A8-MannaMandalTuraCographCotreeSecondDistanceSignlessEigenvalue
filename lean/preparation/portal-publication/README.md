# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The second-largest distance signless Laplacian eigenvalue from the cotree (Open Problem 14.6)

## Original statement

    Determine the exact value of $\theta_2(D^Q(G))$ from the cotree. The Lean target asks for the correctness of the following polynomial recurrence.
    
    For a subtree $U$, let $s$ denote the total distance from one of its leaves to the leaves outside $U$, which is the same for every leaf of $U$. At a leaf, set $F(U,s)=(x-s,1)$. At an internal node $U$ with children $L,R$ of sizes $n_L,n_R$, take $c=1$ at a join and $c=2$ at a union, and set
    $$
    (P_L,R_L)=F(L,s+c n_R),\qquad
    (P_R,R_R)=F(R,s+c n_L),
    $$
    $$
    F(U,s)=\bigl(P_LP_R-c^2R_LR_R,\,
    R_LP_R+P_LR_R+2cR_LR_R\bigr).
    $$
    
    Write $(P_T,R_T)=F(T,0)$. Show that $\theta_2(D^Q(G))$ is the second-largest real root of $P_T$, counting multiplicities.

## Source or original work

    Pallabi Manna, Santanu Mandal and Fernando C. Tura, The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix, arXiv:2611.06981v1 (2026). Open Problem 14.6 (Distance signless Laplacian), §14, printed p. 23, first clause on the exact value of the second-largest eigenvalue in terms of the cotree. The cotree is defined in §1.1. Section 2 defines the distance signless Laplacian, and Proposition 2.6 and equation (1) give the distance rule. Theorem 10.2 supplies the upper bound mentioned in the next clause of the source problem.

## Definitions and assumptions

    Let $G$ be a finite, simple, connected cograph on $n\ge 2$ vertices. A cograph has no induced path on four vertices. Its cotree has the vertices as leaves and labels each internal node by disjoint union or join. A join adds all edges between the child graphs. Refine any node of arity greater than two by binary nodes with the same label. The resulting binary tree $T$ has a join at its root.
    
    Write $D(G)_{uv}=d_G(u,v)$ for shortest-path distance, with $d_G(u,u)=0$, and set
    $$
    \operatorname{Tr}(u)=\sum_v d_G(u,v),\qquad
    D^Q(G)=\operatorname{diag}\bigl(\operatorname{Tr}(u)\bigr)+D(G).
    $$
    The graph has diameter at most two. For distinct leaves $u,v$, their distance is $1$ if their lowest common ancestor is a join and $2$ if it is a union. Order the eigenvalues as $\theta_1\ge\theta_2\ge\cdots\ge\theta_n$, counted with multiplicity.
