(*
 * O95 VIR L1, the MetaPRL arm: K1-K5 are members of L1Lang{sig1}
 * (OBJECT-L1 section 7's programs are terms of the language).  A bound
 * variable written by the syntax as bind{n; l. hd(tl^i l)} (the i-th of n
 * binders) is the de Bruijn variable var{i; n-1-i}; Lang's var rule then
 * applies.
 *)
extends Virl1_syntax

open Basic_tactics

interactive_rw bv_1_0 : bind{1; l. hd{'l}} <--> var{0; 0}
interactive_rw bv_2_0 : bind{2; l. hd{'l}} <--> var{0; 1}
interactive_rw bv_2_1 : bind{2; l. hd{tl{'l}}} <--> var{1; 0}
interactive_rw bv_3_0 : bind{3; l. hd{'l}} <--> var{0; 2}
interactive_rw bv_3_1 : bind{3; l. hd{tl{'l}}} <--> var{1; 1}
interactive_rw bv_3_2 : bind{3; l. hd{tl{tl{'l}}}} <--> var{2; 0}
interactive_rw bv_4_1 : bind{4; l. hd{tl{'l}}} <--> var{1; 2}
interactive_rw bv_4_2 : bind{4; l. hd{tl{tl{'l}}}} <--> var{2; 1}
interactive_rw bv_4_3 : bind{4; l. hd{tl{tl{tl{'l}}}}} <--> var{3; 0}

interactive k1_lang : sequent { <H> >- k1 in L1Lang{sig1} }
interactive k2_lang : sequent { <H> >- k2 in L1Lang{sig1} }
interactive k3_lang : sequent { <H> >- k3 in L1Lang{sig1} }
interactive k4_lang : sequent { <H> >- k4 in L1Lang{sig1} }
interactive k5_lang : sequent { <H> >- k5 in L1Lang{sig1} }
