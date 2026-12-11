# Sources for the Lean axioms

Use the [axiom guide](axiom-review.md) to look up a Lean declaration. The entries below give the editions and results used to check its assumptions. The [manuscript bibliography](../manuscript/references.bib) supplies the paper’s citation keys. Source access was partial or indirect for Artin (1955), Sims (1971), Rónyai (1990), Kleidman–Liebeck (1990), Cohen–Ivanyos–Wales (1997), Ivanyos (2000), and Seress (2003). The corresponding notes identify the available evidence.

<a id="1955-artin"></a>

### Art55 · The Orders of the Classical Simple Groups (1955)

The comparison of orders enters the identification of the type and field in the semilinear-isomorphism axiom. Taylor 11.54 independently separates the equal-order odd orthogonal and symplectic groups. Wiley full text was unavailable. [Source](https://doi.org/10.1002/cpa.3160080403)

<a id="1960-steinberg"></a>

### Ste60 · Automorphisms of Finite Linear Groups (1960)

Theorem 3.2 and §§3.3–3.6 describe automorphisms of a fixed group. Comparing two matrix realizations also needs identification of their projective groups and an explicit action on natural coordinates. [Source](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/16023F257E0F21D57873B1450E9F15E4/S0008414X00010245a.pdf/automorphisms-of-finite-linear-groups.pdf)

<a id="1967-steinberg"></a>

### SteinbergLectures · Lectures on Chevalley Groups (1967)

Use the Yale numbering. Theorems 41 and 43 give the tensor-product and finite-restriction theorems. Applying them requires identifying the rational simple module and its restricted weight. They do not construct the square submodule requested in Lean. [Source](https://www.math.utah.edu/~ptrapa/math-library/steinberg/steinberg-yale-notes.pdf)

<a id="1971-sims"></a>

### Sims71 · Computation with Permutation Groups (1971)

Historical stabilizer-chain source. The publisher lists pp. 23–28. The polynomial complexity and constructive output can be checked in the Furst–Hopcroft–Luks, Luks and Kantor–Luks papers. The publisher’s PDF request returned HTTP 403. [Source](https://doi.org/10.1145/800204.806264)

<a id="1980-furst-hopcroft-luks"></a>

### FHL · Polynomial-Time Algorithms for Permutation Groups (1980)

Cornell technical report 80-442. Supports the polynomial complexity of stabilizer-chain computations used by the Sims family. [Source](https://ecommons.cornell.edu/server/api/core/bitstreams/03ac33d8-800e-4f42-8719-bd730caaa8ad/content)

<a id="1981-steinberg"></a>

### SteinbergCoveringsII · Generators, Relations and Coverings of Algebraic Groups, II (1981)

Theorem 1.1 and p. 528 cover split and twisted simply connected groups. For the natural orthogonal group the extra argument descends a section through the prime-to-characteristic kernel of Spin → Ω. [Source](https://www-users.cse.umn.edu/~reiner/REU/REU2019notes/steinberg-covering-groups.pdf)

<a id="1990-kantor-luks"></a>

### KantorLuks90 · Computing in Quotient Groups (1990)

The constructive convention is in §3. Section 4 lists P1, P2(i), P3(i), P6(i), P10(iii), P15(i) and P16(i). In P6 the first subgroup normalizes the second. Lean’s centralizer uses exactly that promise modulo the kernel. [Source](https://pages.uoregon.edu/kantor/PAPERS/quotient.pdf)

<a id="1990-kleidman-liebeck"></a>

### KL90 · The Subgroup Structure of the Finite Classical Groups (1990)

Chapter 2 covers the needed subjects. Theorem 2.1.4 and Proposition 2.9.2 are cited by Bors and Gill respectively. The public publisher material retrieved was the table of contents. The numbered statements have only indirect confirmation here. [Source](https://doi.org/10.1017/CBO9780511629235.004) · [Publisher’s contents](https://assets.cambridge.org/97805213/59498/toc/9780521359498_toc.pdf)

<a id="1990-ronyai"></a>

### Ron90 · Computing the Structure of Finite Algebras (1990)

The publisher’s abstract describes the structural computations. Its PDF was unavailable. For the exact deterministic dependence on the characteristic and explicit quotient map see Ivanyos–Qiao, Theorem 18. [Source](https://doi.org/10.1016/S0747-7171(08)80017-X)

<a id="1992-luks"></a>

### Luks92 · Computing in Solvable Matrix Groups (1992)

Supplement to the quotient-library application. See Lemma 4.2 for the kernel computation using a presentation. [Source](https://ix.cs.uoregon.edu/~luks/solmatgrp.pdf)

<a id="1992-shoup"></a>

### Shoup92 · Searching for Primitive Roots in Finite Fields (1992)

Theorem 1 constructs a set containing a primitive element. Taking all candidate diagonal generators suffices for a generating set of a general linear group in the deterministic unit-group argument. [Source](https://www.shoup.net/papers/primroots.pdf)

<a id="1992-taylor"></a>

### Taylor92 · The Geometry of the Classical Groups (1992)

Author’s electronic edition, recovered from an archived copy. Use 7.4 for Witt extension, the proofs of 10.20 and 10.23 for unitary transvections, and 11.32, 11.43, 11.46, 11.50–51 for Wall forms, Dickson invariant, Siegel transformations and spinor norm. The finite-rank and nondegeneracy hypotheses exclude the stated exceptions. [Source](https://web.archive.org/web/20260517150411id_/https://www.maths.usyd.edu.au/u/don/papers/gcg.pdf)

<a id="1993-luks"></a>

### luks-dimacs · Permutation Groups and Polynomial-Time Computation (1993)

Oregon report CIS 93-01. Section 3 lists orbit, stabilizer, order, membership, transporter and normal closure. Constructive membership also needs generator words. [Source](https://www.cs.uoregon.edu/Reports/TR-1993-001.pdf)

<a id="1997-babai-luks-seress"></a>

### BLS · Fast Management of Permutation Groups I (1997)

Theorem 1.1 gives explicit deterministic bounds for stabilizer chains. This supplies an explicit running-time bound for the permutation-group axioms. [Source](https://ix.cs.uoregon.edu/~luks/fast.pdf)

<a id="1997-cohen-ivanyos-wales"></a>

### CIW97 · Finding the Radical of an Algebra of Linear Transformations (1997)

Section 4, Algorithm 1 (p. 190) takes a basis of the matrix algebra and returns a basis of its radical, using semilinear equation solving. Section 4.1 analyzes the cost. The author-posted text gives this statement. The publisher’s PDF was inaccessible and the SZTAKI record supplies no full text. Ivanyos–Qiao Theorem 18 also covers the budgeted radical axiom. [Source](https://doi.org/10.1016/S0022-4049(97)00010-8)

<a id="1997-de-graaf-ivanyos-kuronya-ronyai"></a>

### GIKR97 · Computing Levi Decompositions in Lie Algebras (1997)

Theorem 3.1 treats finite associative algebras provided by structure constants. This is a supporting joint citation in Ron90.lean. [Source](https://math.bme.hu/~kalex/Papers/LeviDecomposition.pdf)

<a id="1999-franjou-friedlander-scorichenko-suslin"></a>

### FFSS99 · General Linear and Functor Cohomology over Finite Fields (1999)

Corollary A.19 compares functor Ext with finite-rank group Ext for n ≥ 2m + 2d. The three axioms further specialize the functors and calculate vanishings. [Source](https://arxiv.org/pdf/math/9909194)

<a id="2000-ivanyos"></a>

### Iva00 · Fast Randomized Algorithms for the Structure of Matrix Algebras over Finite Fields (2000)

Joint citation for algebra algorithms. The proceedings PDF was unavailable. Chapter 6 of the 2007 author thesis develops the randomized algorithm. The deterministic bound in Lean has separate support in IQ19. [Source](https://doi.org/10.1145/345542.345620)

<a id="2001-lubeck"></a>

### Lubeck01 · Small Degree Representations of Finite Chevalley Groups in Defining Characteristic (2001)

Author’s revision dated 2016. Theorem 5.1 and Table 2 give dimensions at large rank. Matching these to the square dimensions identifies the symmetric and exterior square simples before applying finite restriction. [Source](https://www.math.rwth-aachen.de/~Frank.Luebeck/preprints/smdegdefchar_v2.pdf)

<a id="2002-maroti"></a>

### Maróti · On the Orders of Primitive Groups (2002)

Corollary 1.5 is the upstream permutation-group estimate used in the justification of GMP Proposition 6.1. [Source](https://users.renyi.hu/~maroti/primitive.pdf)

<a id="2003-seress"></a>

### Seress03 · Permutation Group Algorithms (2003)

The cited stabilizer-chain chapters were unavailable in full. The publisher’s introduction excerpt is labeled separately. See Luks §3 and the polynomial-time permutation-group papers. [Source](https://www.cambridge.org/core/books/permutation-group-algorithms/199629665EC545A10BCB99FFE6AAFD25) · [Publisher’s excerpt](https://assets.cambridge.org/97805216/61034/excerpt/9780521661034_excerpt.pdf)

<a id="2005-guralnick-tiep"></a>

### GuralnickTiep2005 · Decompositions of Small Tensor Powers and Larsen’s Conjecture (2005)

The modular discussion in §3.2 identifies constituents over the algebraic closure. Restriction to the concrete finite groups and descent to their defining field require additional arguments. [Source](https://arxiv.org/pdf/math/0502080) · [Original TeX](https://arxiv.org/src/math/0502080)

<a id="2007-ivanyos-thesis"></a>

### Ivanyos thesis · Classical and Quantum Algorithms for Algebraic Problems (2007)

Author’s supporting account for Iva00. Chapter 6 is based on the ISSAC paper and concerns randomized algorithms for the radical and a Wedderburn complement. [Source](https://real-d.mtak.hu/260/1/Ivanyos_Gabor-dr.pdf)

<a id="2008-brooksbank-obrien"></a>

### BO08 · Constructing the Group Preserving a System of Forms (2008)

The unit-group algorithm in Theorem 2.3 is Las Vegas. Remark 2.2 discusses primitive elements. GQ Theorem 6 supplies the deterministic statement used by Lean. [Source](https://www.math.auckland.ac.nz/~obrien/research/ijac.pdf)

<a id="2008-dipper-doty-hu"></a>

### DipperDotyHu · Brauer Algebras, Symplectic Schur Algebras and Schur–Weyl Duality (2008)

Proposition 1.3 describes the image of GSp on tensor space over an infinite field. Equation (1.1) identifies its span with that of Sp over an algebraically closed field. In degree two the Brauer generators are signed swap and contraction. [Source](https://arxiv.org/pdf/math/0503545) · [Original TeX](https://arxiv.org/src/math/0503545)

<a id="2009-benson-doty"></a>

### BensonDoty09 · Schur–Weyl Duality over Finite Fields (2009)

Corollary 4.4 applies to both GL and SL over a field with more than r elements. At r = 2 the place permutation is transpose in Lean’s matrix model. See also item 2 of Doty’s errata. [Source](https://arxiv.org/pdf/0805.1235) · [Author’s errata](https://doty.math.luc.edu/pubs/errata.pdf) · [Original TeX](https://arxiv.org/src/0805.1235)

<a id="2009-gill"></a>

### Gill · Transitive Projective Planes and Insoluble Groups (2009)

Lemma 3.1 explicitly attributes the simplicity exceptions to Kleidman–Liebeck Proposition 2.9.2. This is secondary evidence for that particular attribution. [Source](https://arxiv.org/pdf/0903.3302) · [Original TeX](https://arxiv.org/src/0903.3302)

<a id="2010-djament-vespa"></a>

### DjamentVespa2010 · Sur l’homologie des groupes orthogonaux et symplectiques à coefficients tordus (2010)

Corollaries 3.32–3.33 give the rank range 2i + d + 6 and the symplectic comparison. In cohomology the free functor on the exterior square is the first Ext argument. Identifying Lean’s restriction/projection with stabilization is a separate step. [Source](https://arxiv.org/pdf/0808.4035) · [Original TeX](https://arxiv.org/src/0808.4035)

<a id="2011-babai-codenotti-grochow-qiao"></a>

### BCGQ11 · Code Equivalence and Group Isomorphism (2011)

Earlier result cited by Grochow–Qiao in the discussion of radical-free groups. BCQ12 §5.3 and the Grochow–Qiao introduction provide the specific support used for the full coset. [Source](https://people.cs.uchicago.edu/~laci/papers/soda11.pdf)

<a id="2011-jaikin-zapirain-pyber"></a>

### JZP11 · Random Generation of Finite and Profinite Groups and Group Enumeration (2011)

Corrected author copy. Proposition 5.7 describes the large component and tensor decomposition for primitive actions. See the prime-field formulation in HMPQ Theorem 3.1. [Source](https://andreijaikin.wordpress.com/wp-content/uploads/2024/03/pfgsmallcorrections.pdf)

<a id="2012-babai-codenotti-qiao"></a>

### BCQ12 · Polynomial-Time Isomorphism Test for Groups with No Abelian Normal Subgroups (2012)

Theorem 1 states decision. Corollary 1(b) lists isomorphisms in the unique-minimal-normal case. Section 5.3 constructs cosets for the general case. The full output is also explicitly attributed to BCQ in Grochow–Qiao’s introduction. [Source](https://people.cs.uchicago.edu/~laci/papers/icalp12.pdf)

<a id="2015-grochow-qiao"></a>

### GQ2015Arxiv · Polynomial-Time Isomorphism Test of Groups that Are Tame Extensions (2015)

The introduction records the full coset for groups without abelian normal subgroups. Theorem 6 explicitly states deterministic unit-group generation in time polynomial in the matrix dimension and p. [Source](https://arxiv.org/pdf/1507.01917) · [Original TeX](https://arxiv.org/src/1507.01917)

<a id="2016-bors"></a>

### Bors · Fibers of Automorphic Word Maps and an Application to Composition Factors (2016)

Cites Kleidman–Liebeck Theorem 2.1.4 for automorphisms of classical groups at large rank. Useful for checking the attribution, without replacing inspection of the cited book. [Source](https://arxiv.org/pdf/1608.00131) · [Original TeX](https://arxiv.org/src/1608.00131)

<a id="2017-guralnick-maroti-pyber"></a>

### GMP17 · Normalizers of Primitive Permutation Groups (2017)

Proposition 6.1 applies to every subgroup of the symmetric group. Set d = 4 and retain one nonalternating simple quotient in its product of composition-factor orders. [Source](https://arxiv.org/pdf/1603.00187) · [Original TeX](https://arxiv.org/src/1603.00187)

<a id="2018-ivanyos-qiao-subrahmanyam"></a>

### IQS18 · Constructive Non-Commutative Rank Computation Is in Deterministic Polynomial Time (2018)

Theorem 1.5 handles sufficiently large fields. Corollary 1.7(2) constructs an optimal shrunk subspace over the input field even for small finite fields. [Source](https://arxiv.org/pdf/1512.03531) · [Original TeX](https://arxiv.org/src/1512.03531)

<a id="2019-halasi-maroti-pyber-qiao"></a>

### HMPQ19 · An Improved Diameter Bound for Finite Simple Groups of Lie Type (2019)

Theorem 3.1 gives a quasisimple normal component, natural action on one tensor factor and index at most the fifth power of the vector-space cardinality. Lean further expresses the standard action on every simple component after restriction of scalars. [Source](https://arxiv.org/pdf/1812.04566) · [Original TeX](https://arxiv.org/src/1812.04566)

<a id="2019-ivanyos-qiao"></a>

### IQ19 · Algorithms Based on ∗-Algebras, and Their Applications to Isomorphism of Polynomials with One Secret, Group Isomorphism, and Polynomial Identity Testing (2019)

Theorem 18 in arXiv v3 outputs a radical basis and a surjective map onto a sum of full matrix algebras with that kernel. The deterministic bound allows polynomial dependence on the characteristic. [Source](https://arxiv.org/pdf/1708.03495) · [Original TeX](https://arxiv.org/src/1708.03495)

<a id="2023-grochow-qiao"></a>

### TI4, arXiv · On the Complexity of Isomorphism Problems for Tensors, Groups, and Polynomials IV (2023)

Theorem 1.10 in v2 is the linear-length reduction among five actions. The v1 number is 1.7. Corollary 1.6 cited by the manuscript is from the later STOC edition. [Source](https://arxiv.org/pdf/2306.16317) · [Original TeX](https://arxiv.org/src/2306.16317)

<a id="2023-putman"></a>

### PutmanTwisted · A New Approach to Twisted Homological Stability, with Applications to Congruence Subgroups (2023)

Theorem 12.1 with the field stable-range parameter 2 gives n ≥ 2i + 2e + 2 for positive degree bound e and starting rank zero. Application to Lean’s coefficient systems requires functoriality and the polynomial-degree check. [Source](https://academicweb.nd.edu/~andyp/papers/TwistedStability.pdf) · [Original TeX](https://arxiv.org/src/2109.14015)

<a id="2024-ivanyos-mendoza-qiao-sun-zhang"></a>

### IMQSZ · Faster Isomorphism Testing of p-Groups of Frattini Class 2 (2024)

FOCS publication. Cited jointly in the background running-time comparison surrounding the TI4 corollary. The Lean TI4 axioms concern reductions. [Source](https://chuanqizhang.com/assets/pdf/pdf/focs24.pdf)

<a id="2025-grochow-qiao"></a>

### TI4, STOC · On the Complexity of Isomorphism Problems for Tensors, Groups, and Polynomials IV (2025)

Published edition. Theorem 1.10 gives the linear-length reductions. Corollary 1.6 is the historical running-time bound associated with those reductions and the improved algorithm. This resolves the numbering discrepancy with arXiv. [Source](https://opus.lib.uts.edu.au/bitstream/10453/189643/2/3717823.3718282.pdf)
