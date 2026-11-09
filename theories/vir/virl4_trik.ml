(*
 * O95 VIR L4, the MetaPRL arm: the triple WITH LOCK KNOWLEDGE (DECLARATIONS-L4 F17, declared before this module).
 * virl4_tri's safe4 with a knowledge g carried: g lists lock IDENTITIES (id, base, length, invariant index), tied at every
 * step to the real lock table (ktie), never shrinking along a step.  safe4K is Kripke in g: each step is checked in every
 * tied world extending g (F17's second amendment), so safety is monotone in g.  Assertions read g; satisfaction is up-closed
 * in g by construction (holdsK).  virl4_tri and virl4_rules are not edited; this is a separate module pair.
 *)
extends Virl4_rules

open Basic_tactics
open Itt_squiggle

(* A knowledge entry is (l, (p, (n, i))): lock id, region base, region length, invariant index. *)
define unfold_KEnt : KEnt <--> int * (int * (int * int))
define unfold_Know : Know <--> list{KEnt}
define unfold_AssnK : AssnK <--> (Know -> Assn)

(* g0 is within g: every entry of g0 is an entry of g. *)
define unfold_ksub : ksub{'g0; 'g} <--> (all x: KEnt. (mem{'x; 'g0; KEnt} => mem{'x; 'g; KEnt}))

(* The tie to the real table: each entry's base and index are the table's columns, and a free lock's length is the pool's. *)
define unfold_ktie : ktie{'g; 'k; 'si} <-->
   ((all l: int. all p: int. all n: int. all i: int. (mem{('l, ('p, ('n, 'i))); 'g; KEnt} =>
      (lget{fst{'k}; 'l} = inl{'p} in int + unit & lget{snd{snd{'k}}; 'l} = inl{'i} in int + unit &
       (lkfree{'k; 'l} => lget{st_r{'si}; 'p} = inl{'n} in int + unit)))) &
    (all l: int. all p: int. all n: int. all i: int. all p2: int. all n2: int. all i2: int.
       (mem{('l, ('p, ('n, 'i))); 'g; KEnt} => mem{('l, ('p2, ('n2, 'i2))); 'g; KEnt} => 'n = 'n2 in int)))

(* Satisfaction, up-closed in the knowledge. *)
define unfold_holdsK : holdsK{'P; 'g; 's} <--> (exst g0: Know. (ksub{'g0; 'g} & holds{'P 'g0; 's}))

(* The step-indexed safety with knowledge, as a function of (e, s, g) by ind on n. *)
define unfold_safe4K : safe4K{'n; 'e; 's; 'g; 'J; 'Q} <-->
   (ind{'n; lambda{e. lambda{s. lambda{g. "true"}}}; m, r. lambda{e. lambda{s. lambda{g.
      ((all u: "assert"{is_terminal{'e}}. decide{retv4{'e}; w. holdsK{'Q 'w; 'g; 's}; x. void}) &
       (all sf: Store. all si: Store. all s0: Store. all k: Locks.
          (invs{'J; 'k; 'si} => all gw: Know. (ksub{'g; 'gw} => ktie{'gw; 'k; 'si} => st_union3{'s0; 's; 'si; 'sf} => store_ok{'s0} =>
             ("not"{fault4{('e, ('s0, 'k))} = btrue in bool} &
              (all c: Cfg4. (mem{'c; l4succ{('e, ('s0, 'k))}; Cfg4} =>
                 exst s1: Store. exst si1: Store. exst g1: Know.
                    (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & ('r fst{'c} 's1 'g1)))))))))}}}} 'e 's 'g)

define unfold_triple4K : triple4K{'J; 'P; 'e; 'Q} <-->
   (all n: nat. all s: Store. all g: Know. (holdsK{'P; 'g; 's} => safe4K{'n; 'e; 's; 'g; 'J; 'Q}))

(* Star on the store part, each side up-closed on its own then joined at the same knowledge (F17 amendment). *)
define unfold_starK : starK{'P; 'R} <-->
   lambda{g. lambda{s. exst s1: Store. exst s2: Store. (st_union{'s; 's1; 's2} & holdsK{'P; 'g; 's1} & holdsK{'R; 'g; 's2})}}

(* The embedding of L2's assertions: constant in the knowledge. *)
define unfold_liftK : liftK{'P} <--> lambda{g. 'P}

dform kent_df : KEnt = `"KEnt"
dform know_df : Know = `"Know"
dform assnk_df : AssnK = `"AssnK"
dform ksub_df : ksub{'g0; 'g} = `"ksub(" slot{'g0} `"; " slot{'g} `")"
dform ktie_df : ktie{'g; 'k; 'si} = `"ktie(" slot{'g} `"; " slot{'k} `"; " slot{'si} `")"
dform holdsK_df : holdsK{'P; 'g; 's} = `"holdsK(" slot{'P} `"; " slot{'g} `"; " slot{'s} `")"
dform safe4K_df : safe4K{'n; 'e; 's; 'g; 'J; 'Q} = `"safe4K{" slot{'n} `"; " slot{'e} `"; " slot{'s} `"; " slot{'g} `"}"
dform triple4K_df : triple4K{'J; 'P; 'e; 'Q} = `"{" slot{'P} `"} " slot{'e} `" {" slot{'Q} `"}K"

(* Well-formedness. *)
interactive kent_univ {| intro [] |} : sequent { <H> >- KEnt in univ[1:l] }
interactive kent_wf {| intro [] |} : sequent { <H> >- KEnt Type }
interactive know_univ {| intro [] |} : sequent { <H> >- Know in univ[1:l] }
interactive know_wf {| intro [] |} : sequent { <H> >- Know Type }
interactive assnk_univ {| intro [] |} : sequent { <H> >- AssnK in univ[2:l] }
interactive assnk_wf {| intro [] |} : sequent { <H> >- AssnK Type }

interactive ksub_univ {| intro [] |} :
   [wf] sequent { <H> >- 'g0 in Know } -->
   [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- ksub{'g0; 'g} in univ[1:l] }

interactive ktie_univ {| intro [] |} :
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'si in Store } -->
   sequent { <H> >- ktie{'g; 'k; 'si} in univ[1:l] }

interactive holdsK_univ {| intro [] |} :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{'P; 'g; 's} in univ[1:l] }

interactive safe4K_univ {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g; 'J; 'Q} in univ[1:l] }

interactive triple4K_univ {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q} in univ[1:l] }

(* The step equations (the definition read one level). *)
interactive_rw safe4K_zero : safe4K{0; 'e; 's; 'g; 'J; 'Q} <--> "true"

interactive_rw safe4K_succ : ('n in nat) --> safe4K{'n +@ 1; 'e; 's; 'g; 'J; 'Q} <-->
   ((all u: "assert"{is_terminal{'e}}. decide{retv4{'e}; w. holdsK{'Q 'w; 'g; 's}; x. void}) &
    (all sf: Store. all si: Store. all s0: Store. all k: Locks.
       (invs{'J; 'k; 'si} => all gw: Know. (ksub{'g; 'gw} => ktie{'gw; 'k; 'si} => st_union3{'s0; 's; 'si; 'sf} => store_ok{'s0} =>
          ("not"{fault4{('e, ('s0, 'k))} = btrue in bool} &
           (all c: Cfg4. (mem{'c; l4succ{('e, ('s0, 'k))}; Cfg4} =>
              exst s1: Store. exst si1: Store. exst g1: Know.
                 (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                  st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q}))))))))

(* The same as types. *)
interactive ksub_wf {| intro [] |} :
   [wf] sequent { <H> >- 'g0 in Know } -->
   [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- ksub{'g0; 'g} Type }

interactive ktie_wf {| intro [] |} :
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'si in Store } -->
   sequent { <H> >- ktie{'g; 'k; 'si} Type }

interactive holdsK_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{'P; 'g; 's} Type }

interactive safe4K_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g; 'J; 'Q} Type }

interactive starK_univ {| intro [] |} :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   sequent { <H> >- starK{'P; 'R} in AssnK }

interactive liftK_univ {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   sequent { <H> >- liftK{'P} in AssnK }

(* The knowledge order. *)
interactive ksub_refl {| intro [] |} :
   [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- ksub{'g; 'g} }

interactive ksub_trans 'g1 :
   [wf] sequent { <H> >- 'g0 in Know } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 'g2 in Know } -->
   sequent { <H> >- ksub{'g0; 'g1} } -->
   sequent { <H> >- ksub{'g1; 'g2} } -->
   sequent { <H> >- ksub{'g0; 'g2} }

(* Satisfaction is up-closed (every assertion is persistent in the knowledge). *)
interactive holdsK_mono 'g :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- ksub{'g; 'g1} } -->
   sequent { <H> >- holdsK{'P; 'g; 's} } -->
   sequent { <H> >- holdsK{'P; 'g1; 's} }

(* safe4K is monotone in the knowledge (no induction: one level read; a larger g quantifies over fewer worlds). *)
interactive safe4K_kmono_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. all g: Know. all g1: Know.
      (ksub{'g; 'g1} => safe4K{'n; 'e; 's; 'g; 'J; 'Q} => safe4K{'n; 'e; 's; 'g1; 'J; 'Q}) }

interactive safe4K_kmono 'g :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- ksub{'g; 'g1} } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g; 'J; 'Q} } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g1; 'J; 'Q} }

(* safe4K is down-closed in the step index. *)
interactive safe4K_mono_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- all n: nat. all m: nat. all e: BTerm{0}. all s: Store. all g: Know.
      ('m <= 'n => safe4K{'n; 'e; 's; 'g; 'J; 'Q} => safe4K{'m; 'e; 's; 'g; 'J; 'Q}) }

(* starK's introduction at one knowledge, from the two sides' stores. *)
interactive starK_intro 's1 's2 :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } -->
   sequent { <H> >- holdsK{'P; 'g; 's1} } -->
   sequent { <H> >- holdsK{'R; 'g; 's2} } -->
   sequent { <H> >- holdsK{starK{'P; 'R}; 'g; 's} }

(* The embedding reads L2's statement. *)
interactive holdsK_lift_intro :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{'P; 's} } -->
   sequent { <H> >- holdsK{liftK{'P}; 'g; 's} }

interactive holdsK_lift_elim 'g :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{liftK{'P}; 'g; 's} } -->
   sequent { <H> >- holds{'P; 's} }

(* The terminal clause under a frame: Q at s gives Q * R at s (+) sR, at the same knowledge. *)
interactive term_frame_eK :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [wf] sequent { <H> >- 'sp in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   sequent { <H> >- "assert"{is_terminal{'e}} } -->
   sequent { <H>; a: st_union{'sp; 's; 'sR}; b: holdsK{'R; 'g; 'sR}; d: decide{retv4{'e}; w. holdsK{'Q 'w; 'g; 's}; x. void} >-
      decide{retv4{'e}; w. holdsK{lambda{v. starK{'Q 'v; 'R}} 'w; 'g; 'sp}; x. void} }

(* THE FRAME RULE with knowledge, by induction on the step index: the frame rides in the environment's frame at every
   step, and R is carried to the successor's knowledge by up-closure (holdsK_mono). *)
interactive safe4K_frame_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. all sR: Store. all sp: Store. all g: Know.
      (st_union{'sp; 's; 'sR} => holdsK{'R; 'g; 'sR} => safe4K{'n; 'e; 's; 'g; 'J; 'Q} =>
         safe4K{'n; 'e; 'sp; 'g; 'J; lambda{v. starK{'Q 'v; 'R}}}) }

interactive triple4K_frame :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{'P; 'R}; 'e; lambda{v. starK{'Q 'v; 'R}}} }

(* THE let RULE with knowledge (F15 let's statement on triple4K): the body premise is read at the bound term's final
   knowledge, which the let reaches unchanged (a let-at-ret step is the thread's, touches no lock, and keeps g). *)
interactive safe4K_let_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   sequent { <H> >- all v: BTerm{0}. all m: nat. all s1: Store. all g: Know. (holdsK{'R 'v; 'g; 's1} => safe4K{'m; 'e2['v]; 's1; 'g; 'J; 'Q}) } -->
   sequent { <H> >- all n: nat. all e1: BTerm{0}. all s: Store. all g: Know.
      (safe4K{'n; 'e1; 's; 'g; 'J; 'R} => safe4K{'n; e_let{'ty; 'e1; x. 'e2['x]}; 's; 'g; 'J; 'Q}) }

interactive triple4K_let 'R :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0} >- triple4K{'J; 'R 'v; 'e2['v]; 'Q} } -->
   sequent { <H> >- triple4K{'J; 'P; e_let{'ty; 'e1; x. 'e2['x]}; 'Q} }

(* The successor post of safe4K_succ, at each of its three binders, as a type (a witness's wf goal, closed by one lemma). *)
interactive postK3_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- fst{'c} in BTerm{0} } -->
   [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'gw in Know } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q}) Type }

interactive postK2_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- fst{'c} in BTerm{0} } -->
   [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'gw in Know } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (exst g1: Know. (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q})) Type }

interactive postK1_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- fst{'c} in BTerm{0} } -->
   [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'gw in Know } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (exst si1: Store. exst g1: Know. (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q})) Type }

(* The par's safety from its sides' and its body's, by induction on the step index; both sides at the SAME knowledge
   (F17), a side's step extending it and the other side carried along by safe4K_kmono. *)
interactive safe4K_par_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q1 in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q2 in BTerm{0} -> AssnK } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   sequent { <H> >- all v1: BTerm{0}. all v2: BTerm{0}. all m: nat. all s: Store. all g: Know.
      (holdsK{starK{'Q1 'v1; 'Q2 'v2}; 'g; 's} => safe4K{'m; 'e['v1; 'v2]; 's; 'g; 'J; 'Q}) } -->
   sequent { <H> >- all n: nat. all e1: BTerm{0}. all e2: BTerm{0}. all s1: Store. all s2: Store. all s: Store. all g: Know.
      (st_union{'s; 's1; 's2} => safe4K{'n; 'e1; 's1; 'g; 'J; 'Q1} => safe4K{'n; 'e2; 's2; 'g; 'J; 'Q2} =>
         safe4K{'n; e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}; 's; 'g; 'J; 'Q}) }

(* THE par RULE with knowledge: {P1} e1 {Q1}K, {P2} e2 {Q2}K and, for every closed v1 v2, {Q1 v1 * Q2 v2} e[v1; v2] {Q}K
   give {P1 * P2} par {Q}K; the two sides share one knowledge, and no side condition names a region. *)
interactive triple4K_par 'Q1 'Q2 :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P1 in AssnK } -->
   [wf] sequent { <H> >- 'P2 in AssnK } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q1 in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q2 in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P1; 'e1; 'Q1} } -->
   sequent { <H> >- triple4K{'J; 'P2; 'e2; 'Q2} } -->
   sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- triple4K{'J; starK{'Q1 'v1; 'Q2 'v2}; 'e['v1; 'v2]; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{'P1; 'P2}; e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}; 'Q} }
