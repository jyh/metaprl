doc <:doc<
   @spelling{LICS Crary Crary's PER PERs adm elim wf valuetype Nuprl inl inr}
   @module[Itt_bar]

   Partial (bar) types for ITT, in the PER style of Constable and Smith.
   Written for O95 (the VIR program, council 2026-11-02 section C): the
   denotation of a VIR program is a partial function, and its codomain is a
   bar type, so no fuel is needed and termination is a theorem per program.

   Three terms, each in the order the Captain asked for: (1) declare the
   term, (2) its wf rule, (3) its intro rule, (4) its elim rule.

   @begin[itemize]
   @item{<<halts{'t}>>: t evaluates to a canonical form (written t halts).}
   @item{<<bar{'T}>>: the partial type over T.  Its equality, a PER:
         t1 = t2 in bar(T) iff (t1 halts iff t2 halts) and
         (t1 halts implies t1 = t2 in T).}
   @item{<<adm{'T}>>: T is admissible, the side condition of fixpoint
         induction.  Its intro rules are a subset of Crary's syntactic
         characterization.}
   @end[itemize]

   Every rule written @tt{prim} below is a new axiom of the framework, and
   its comment names what justifies it in the PER semantics.  Every rule
   written @tt{interactive} is proved from them in this file.

   References: S. F. Smith, Partial Objects in Type Theory (PhD thesis,
   Cornell, 1989); R. L. Constable and S. F. Smith, Partial objects in
   constructive type theory (LICS 1987); K. Crary, Admissibility of fixpoint
   induction over partial types (CADE 1998), which also gives the
   counterexample showing that fixpoint induction is unsound without an
   admissibility condition (Smith's paradox).

   @docoff
   ----------------------------------------------------------------

   @begin[license]
   This file is part of MetaPRL, a modular, higher order
   logical framework that provides a logical programming
   environment for OCaml and other languages.

   This program is free software; you can redistribute it and/or
   modify it under the terms of the GNU General Public License
   as published by the Free Software Foundation; either version 2
   of the License, or (at your option) any later version.

   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.
   @end[license]
>>
extends Itt_theory

doc docoff

open Basic_tactics

(************************************************************************
 * TERMS (step 1)                                                       *
 ************************************************************************)

declare halts{'t}
declare valuetype{'T}
declare bar{'T}
declare adm{'T}

dform valuetype_df : valuetype{'T} = `"valuetype(" slot{'T} `")"
dform halts_df : halts{'t} = slot{'t} `"↓"
dform bar_df : bar{'T} = `"bar(" slot{'T} `")"
dform adm_df : adm{'T} = `"adm(" slot{'T} `")"

(************************************************************************
 * HALTS                                                                *
 ************************************************************************)

(* Step 2, wf.  PER: halts{t} is the type whose only member is it when t
   evaluates to a canonical form, and the empty type otherwise.  For a CLOSED
   t that is a type; under hypotheses it must also be FUNCTIONAL, and it is
   not for an arbitrary t: with z:top, halts{z} at two top-equal terms (one
   divergent, one a value) are different types, and substitution then turned
   0 halts into fix(f.f) halts and proved <<void>> (found 2026-11-02 19:2x,
   vir-arm-tools/l1/probe-4.mp, kept as the red case).  As in Crary's partial
   types, t halts is a type for t in bar(T): equal members of bar(T) halt
   together, so the type is functional. *)
prim halts_univ 'T :
   [wf] sequent { <H> >- "type"{'T} } -->
   [wf] sequent { <H> >- 't in bar{'T} } -->
   sequent { <H> >- halts{'t} in univ[i:l] }
   = it

interactive halts_type 'T :
   [wf] sequent { <H> >- "type"{'T} } -->
   [wf] sequent { <H> >- 't in bar{'T} } -->
   sequent { <H> >- "type"{halts{'t}} }

(* A value type is a type all of whose members evaluate to canonical forms.
   NOT every type is one, and the first draft of this file assumed it was:
   <<top>> relates every pair of closed terms, divergent ones included
   (Itt_isect.topMemberEquality), so "a member of any type halts" made
   fix(f.f) halt and, with bar_elim and adm{void}, proved <<void>>
   (vir-arm-tools/steps/bar-mutant-top.mp; it is kept as the red case).
   So halts is introduced only through a value type, as in Nuprl. *)
prim valuetype_type {| intro [] |} :
   [wf] sequent { <H> >- "type"{'T} } -->
   sequent { <H> >- "type"{valuetype{'T}} }
   = it

(* PER, for each rule below: the type's PER relates only terms that evaluate
   to its canonical forms (numbers; it; nothing; pairs; inl/inr; lambdas;
   it for an equality). Not value types, on purpose: top, intersections,
   bar types, and anything defined from them. *)
prim valuetype_int {| intro [] |} :
   sequent { <H> >- valuetype{int} }
   = it

prim valuetype_unit {| intro [] |} :
   sequent { <H> >- valuetype{unit} }
   = it

prim valuetype_void {| intro [] |} :
   sequent { <H> >- valuetype{void} }
   = it

prim valuetype_prod {| intro [] |} :
   sequent { <H> >- valuetype{x: 'A * 'B['x]} }
   = it

prim valuetype_union {| intro [] |} :
   sequent { <H> >- valuetype{'A + 'B} }
   = it

prim valuetype_fun {| intro [] |} :
   sequent { <H> >- valuetype{x: 'A -> 'B['x]} }
   = it

prim valuetype_equal {| intro [] |} :
   sequent { <H> >- valuetype{'a = 'b in 'T} }
   = it

(* Step 3, intro.  PER: a member of a value type evaluates to a canonical
   form, which is what halts{t} says. *)
prim halts_intro 'T :
   [wf] sequent { <H> >- valuetype{'T} } -->
   [main] sequent { <H> >- 't in 'T } -->
   sequent { <H> >- halts{'t} }
   = it

(* Step 4, elim.  PER: the only member of halts{t} is it, so a hypothesis
   of it carries no computational content. *)
prim halts_elim {| elim [] |} 'H :
   ('c : sequent { <H>; <J[it]> >- 'C[it] }) -->
   sequent { <H>; x: halts{'t}; <J['x]> >- 'C['x] }
   = 'c

(************************************************************************
 * BAR                                                                  *
 ************************************************************************)

(* Step 2, wf.  PER: bar{T} is built from T's PER by the clause above, so
   equal types give equal bar types, in the same universe. *)
prim bar_univ {| intro [] |} :
   [wf] sequent { <H> >- 'T1 = 'T2 in univ[i:l] } -->
   sequent { <H> >- bar{'T1} = bar{'T2} in univ[i:l] }
   = it

prim bar_type {| intro [] |} :
   [wf] sequent { <H> >- "type"{'T} } -->
   sequent { <H> >- "type"{bar{'T}} }
   = it

(* Step 3, intro, in the equality form: the PER clause read from right to
   left.  The co-halting half CANNOT come from premises under u: halts{t1}:
   such a premise only sees substitutions where t1 halts on both sides, so it
   never establishes that t1 and t2 halt together (the first draft took it
   that way, and with T := top it gave x:top |- x in bar{top}, hence
   halts{x} a type over top and |- void; found by the 2026-11-02 refuter pass,
   probe-5).  Co-halting is therefore WITNESSED by membership in some bar{T0},
   and only the T-equality is proved under u: halts{t1}. *)
prim bar_intro 'T0 :
   [wf] sequent { <H> >- "type"{'T} } -->
   [wf] sequent { <H> >- 't1 = 't2 in bar{'T0} } -->
   [main] sequent { <H>; u: halts{'t1} >- 't1 = 't2 in 'T } -->
   sequent { <H> >- 't1 = 't2 in bar{'T} }
   = it

(* A total member is a partial member: members of a value type halt, on both
   sides of every substitution.  A prim since bar_intro no longer derives it. *)
prim bar_subtype 'T :
   [wf] sequent { <H> >- "type"{'T} } -->
   [wf] sequent { <H> >- valuetype{'T} } -->
   [main] sequent { <H> >- 't1 = 't2 in 'T } -->
   sequent { <H> >- 't1 = 't2 in bar{'T} }
   = it

(* Step 4, elim: the PER clause read from left to right.  Once t1 halts,
   the two members are equal in T. *)
prim bar_elim 'T :
   [main] sequent { <H> >- 't1 = 't2 in bar{'T} } -->
   [main] sequent { <H> >- halts{'t1} } -->
   sequent { <H> >- 't1 = 't2 in 'T }
   = it

(* Application of a partial function.  If f1 diverges so does f2 (co-halting)
   and both applications diverge, because application is strict in its head
   (the only apply redex in the rewrite base is lambda-headed); if they halt,
   they are equal functions into bar{B}. *)
prim bar_apply 'A bind{x. 'B['x]} :
   [main] sequent { <H> >- 'f1 = 'f2 in bar{x: 'A -> bar{'B['x]}} } -->
   [main] sequent { <H> >- 'a1 = 'a2 in 'A } -->
   sequent { <H> >- ('f1 'a1) = ('f2 'a2) in bar{'B['a1]} }
   = it

(************************************************************************
 * ADM                                                                  *
 ************************************************************************)

(* Step 2, wf.  PER: adm{T} is a proposition about T's PER (closure under
   limits of approximation chains); it is a type when T is. *)
prim adm_type {| intro [] |} :
   [wf] sequent { <H> >- "type"{'T} } -->
   sequent { <H> >- "type"{adm{'T}} }
   = it

(* Step 3, intro: the cases of Crary's syntactic characterization used so
   far.  Each is one of his admissibility lemmas.  Not included, on
   purpose: set types {x:T | P[x]}, where Smith's paradox lives; they need
   Crary's predicate conditions and are added only with them. *)
prim adm_int {| intro [] |} :
   sequent { <H> >- adm{int} }
   = it

prim adm_unit {| intro [] |} :
   sequent { <H> >- adm{unit} }
   = it

prim adm_void {| intro [] |} :
   sequent { <H> >- adm{void} }
   = it

prim adm_bar {| intro [] |} :
   [wf] sequent { <H> >- "type"{'T} } -->
   [main] sequent { <H> >- adm{'T} } -->
   sequent { <H> >- adm{bar{'T}} }
   = it

prim adm_prod {| intro [] |} :
   [main] sequent { <H> >- adm{'A} } -->
   [main] sequent { <H> >- adm{'B} } -->
   sequent { <H> >- adm{'A * 'B} }
   = it

prim adm_union {| intro [] |} :
   [main] sequent { <H> >- adm{'A} } -->
   [main] sequent { <H> >- adm{'B} } -->
   sequent { <H> >- adm{'A + 'B} }
   = it

prim adm_fun {| intro [] |} :
   [wf] sequent { <H> >- "type"{'A} } -->
   [main] sequent { <H>; x: 'A >- adm{'B['x]} } -->
   sequent { <H> >- adm{x: 'A -> 'B['x]} }
   = it

(* Step 4, elim: adm is consumed by exactly one rule, fixpoint induction.
   PER: when T is admissible, the least fixed point of a function on
   bar{T} is the limit of its approximation chain, which stays in bar{T}.
   In the equality form: equal bodies give equal fixed points. *)
prim fix_intro {| intro [] |} :
   [wf] sequent { <H> >- "type"{'T} } -->
   [main] sequent { <H> >- adm{'T} } -->
   [main] sequent { <H>; f: bar{'T} >- 'b1['f] = 'b2['f] in bar{'T} } -->
   sequent { <H> >- fix{f. 'b1['f]} = fix{f. 'b2['f]} in bar{'T} }
   = it

(************************************************************************
 * DERIVED RULES (proved from the rules above)                          *
 ************************************************************************)

doc <:doc<
   @modsection{Derived rules}
   Proved, not assumed.  Equal partial members halt together; a fixed point
   of the identity (a divergent term) is in every admissible bar type.
   bar_subtype is a primitive since 40a89d4fc; see its comment.
>>

interactive bar_halts 'T 't1 :
   [wf] sequent { <H> >- valuetype{'T} } -->
   [main] sequent { <H> >- 't1 = 't2 in bar{'T} } -->
   [main] sequent { <H> >- halts{'t1} } -->
   sequent { <H> >- halts{'t2} }

interactive fix_id_bar :
   [wf] sequent { <H> >- "type"{'T} } -->
   [main] sequent { <H> >- adm{'T} } -->
   sequent { <H> >- fix{f. 'f} in bar{'T} }

doc docoff
