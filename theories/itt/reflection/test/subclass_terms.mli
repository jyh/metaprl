(*
 * A typeclass whose parent is a sort of its own module: the reflected logic
 * must have a rule from the class to its parent (filter_reflect, add_declare_subclass).
 *
 * SubNum -> SubAtom is such a class; SubAtom and SubExp extend Term, which is
 * declared elsewhere, so they give no rule.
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
extends Base_theory

declare typeclass SubAtom -> Term
declare typeclass SubNum -> SubAtom
declare typeclass SubExp -> Term

declare const sub_tt : SubAtom
declare const sub_zero : SubNum
declare sub_ret{'a : SubAtom} : SubExp
