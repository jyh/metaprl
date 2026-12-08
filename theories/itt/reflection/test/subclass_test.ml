(*
 * The reflected sorting logic of subclass_terms on two terms.
 *
 * sub_ret{sub_tt} is sorted by the generated intro rules alone (the control).
 * sub_ret{sub_zero} needs sub_zero : SubAtom, which holds only if the reflection
 * compiler turns the typeclass SubNum -> SubAtom into a rule (intro_term_sub_SubNum).
 *)
(*
 * @begin[license]
 * Copyright (C) 2026 Jason Hickey
 *
 * This program is free software; you can redistribute it and/or
 * modify it under the terms of the GNU General Public License
 * as published by the Free Software Foundation; either version 2
 * of the License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 675 Mass Ave, Cambridge, MA 02139, USA.
 *
 * Author: Jason Hickey
 * @end[license]
 *)
extends Reflect_subclass_terms

open Basic_tactics

interactive ret_tt_sorted : <:xrule<
   <H> >- ProvableSequent{Reflect_subclass_terms!subclass_terms; $`meta_type{| >- meta_member{sub_ret{sub_tt}; SubExp{}} |}}
>>

interactive ret_zero_sorted : <:xrule<
   <H> >- ProvableSequent{Reflect_subclass_terms!subclass_terms; $`meta_type{| >- meta_member{sub_ret{sub_zero}; SubExp{}} |}}
>>
