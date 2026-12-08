doc <:doc<
   @module[Itt_hoas_sequent_term_wf]

   Additional rewrites and rules used for proving well-formedness
   of sequent terms.

   @begin[license]
   Copyright (C) 2005-2006 Mojave Group, Caltech

   This program is free software; you can redistribute it and/or
   modify it under the terms of the GNU General Public License
   as published by the Free Software Foundation; either version 2
   of the License, or (at your option) any later version.

   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with this program; if not, write to the Free Software
   Foundation, Inc., 675 Mass Ave, Cambridge, MA 02139, USA.

   Author: Jason Hickey @email{jyh@cs.caltech.edu}
   @end[license]

   @parents
>>
extends Itt_hoas_sequent_term

open Basic_tactics

topval reduce_length_vlistC : conv
topval squash_hyp_context_bindC : conv
topval reduce_vbind_varC : conv

topval vbind_splitT : tactic
topval reduce_depth_vbind_splitC : conv
topval vbind_bindn_equalT : tactic
topval vbind_substC : conv
topval vbind_substT : tactic
topval vbindSwapC : conv

(*
 * Closes a wf leaf of a step term's intro theorem (completes it or fails);
 * also the sequent_wf_leaf entry for those leaves.
 *)
topval stepIntroLeafT : tactic


(*
 * -*-
 * Local Variables:
 * Fill-column: 100
 * End:
 * -*-
 * vim:ts=3:et:tw=100
 *)
