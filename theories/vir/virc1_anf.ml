(*
 * O95 OBJECT-COMPILER, the MetaPRL arm, stage S1 (part 1): A-normal form for L2
 * (seat brief 2026-11-25-mojave-O95-iii-S1-design.md; fork S1-F0 (b)).
 *
 * anf{e} flattens every bound expression that is itself a binder:
 *    let x <- (let y <- e1 in e3) in e2     ==>  let y <- e1 in (let x <- e3 in e2)
 *    let x <- (y <- o(args); e3) in e2      ==>  y <- o(args); (let x <- e3 in e2)
 * and recurses into let bodies, effect continuations, both arms of an if, and the
 * bodies of lam / fix atoms in ret and app positions (a function's body is
 * reached by an application step, so it must already be flat).  Every other
 * atom is left as it is.  The y-binder moves outward; e2 does not mention y, and
 * in this HOAS encoding bind{y. ...} places e2 under the new binder unchanged.
 *
 * anfk{k; t} is one fix for both sorts: k = 0 an expression, k = 1 an atom.
 *
 * THE THEOREM OF THIS PART (stated before its proof): anf is a LOCKSTEP
 * simulation of -->2 on configurations, so a let-flattened program takes
 * exactly the same steps as its source:
 *    l2step{(e, s)} = inl{(e1, s1)}  ==>  l2step{(anf{e}, s)} = inl{(anf{e1}, s1)}
 *    l2step{(e, s)} = inr{it}        ==>  l2step{(anf{e}, s)} = inr{it}
 * under fo2 (C2 (a)), on closed configurations.  It rests on one commutation
 * lemma: anf{t[v/x]} = anf{t}[anfv{v}/x] for a value v.
 *)
extends Virl2_step

open Basic_tactics

define unfold_anfk : anfk{'k; 't} <-->
   fix{f. lambda{k. lambda{t. dest_bterm{'t; l, r. 't; d, op, st.
   ifthenelse{beq_int{'k; 1};
      (* an atom: flatten inside a lam or fix body *)
      ifthenelse{is_same_op{'op; lam_op};
         mk_term{lam_op; hd{'st} :: bind{x. ('f 0) subst{hd{tl{'st}}; 'x}} :: nil};
      ifthenelse{is_same_op{'op; fix_op};
         mk_term{fix_op; hd{'st} :: hd{tl{'st}} ::
            bind{g. bind{x. ('f 0) subst{subst{hd{tl{tl{'st}}}; 'g}; 'x}}} :: nil};
      't}};
      (* an expression *)
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. 't; d1, op1, st1.
            ifthenelse{is_same_op{'op1; let_op};
               ('f 0) mk_term{let_op; hd{'st1} :: hd{tl{'st1}} ::
                  bind{y. mk_term{let_op; hd{'st} :: subst{hd{tl{tl{'st1}}}; 'y} :: hd{tl{tl{'st}}} :: nil}} :: nil};
            ifthenelse{is_same_op{'op1; eff_op};
               ('f 0) mk_term{eff_op; hd{'st1} :: hd{tl{'st1}} :: hd{tl{tl{'st1}}} ::
                  bind{y. mk_term{let_op; hd{'st} :: subst{hd{tl{tl{tl{'st1}}}}; 'y} :: hd{tl{tl{'st}}} :: nil}} :: nil};
               mk_term{let_op; hd{'st} :: ('f 0) hd{tl{'st}} :: bind{x. ('f 0) subst{hd{tl{tl{'st}}}; 'x}} :: nil}}}};
      ifthenelse{is_same_op{'op; eff_op};
         mk_term{eff_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: bind{x. ('f 0) subst{hd{tl{tl{tl{'st}}}}; 'x}} :: nil};
      ifthenelse{is_same_op{'op; if_op};
         mk_term{if_op; hd{'st} :: ('f 0) hd{tl{'st}} :: ('f 0) hd{tl{tl{'st}}} :: nil};
      ifthenelse{is_same_op{'op; ret_op};
         mk_term{ret_op; ('f 1) hd{'st} :: nil};
      ifthenelse{is_same_op{'op; app_op};
         mk_term{app_op; ('f 1) hd{'st} :: hd{tl{'st}} :: nil};
      't}}}}}}}}}} 'k 't

define unfold_anf : anf{'e} <--> anfk{0; 'e}
define unfold_anfv : anfv{'a} <--> anfk{1; 'a}

(************************************************************************
 * Concrete checks (the definition computes as the header says).
 *)
define unfold_c1t1 : c1t1 <-->
   e_let{ty_int; e_let{ty_int; e_ret{lit1}; y. e_ret{'y}}; x. e_ret{'x}}
define unfold_c1t1f : c1t1f <-->
   e_let{ty_int; e_ret{lit1}; y. e_let{ty_int; e_ret{'y}; x. e_ret{'x}}}

interactive c1t1_anf : sequent { <H> >- anf{c1t1} ~ c1t1f }
interactive c1t1_run : sequent { <H> >- l2run{3; (c1t1, st0)} ~ inl{venc{1}} }
interactive c1t1f_run : sequent { <H> >- l2run{3; (c1t1f, st0)} ~ inl{venc{1}} }
interactive l2t1_anf : sequent { <H> >- anf{l2t1} ~ l2t1 }
