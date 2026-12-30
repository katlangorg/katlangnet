import Proofs.M4.AbsentMembers

/-! Bound every comparison vector, including a vector that is
never referenced by an expression. A forward correspondence on
references alone would leave unreferenced vectors unconstrained.
Keep earlier expression cells and the complete host level table when
proving this fact for a module appended to a populated graph. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {r : lower.Region} {t : Slice U16} {d : raw.Document}

private theorem scopes_arrays {it : Iter raw.Scope} {xs} (tail : Rest it xs)
    (run : bodiesAt r it g = .ok h) : h.links = g.links ∧ h.nodes = g.nodes ∧
      h.levels = g.levels := by
  induction xs generalizing it g with
  | nil =>
    rw [bodiesAt,lower.append_loop4,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩
  | cons s xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [bodiesAt,lower.append_loop4,get,bind_ok] at run
    obtain ⟨⟨_,u⟩,added,run⟩ := returned run
    obtain ⟨⟨_,_⟩,atId,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have cap := u.bodies.property
    rw [(SlotCount.slot added).2] at cap
    obtain ⟨_,again,eq⟩ := Lowering.slot g .Inferred cap
    cases Result.ok_injective (again.symm.trans added)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective ((edit (at_end eq)).symm.trans atId))
    have kept := ih rest run
    exact kept

theorem appended_arrays {unitId reg} (index : Words.Indexed g.names)
    (fits : FitsTables unitId g t d) (run : lower.append unitId t d g = .ok (reg,h)) :
    Keeps g.nodes.val h.nodes.val ∧ h.levels = g.levels ∧
    ∃ ys, h.links.val = g.links.val ++ ys ∧
      List.Forall₂ (fun xs (vs : Vec graph.Link) =>
        List.Forall₂ (Link (baseOf unitId g)) xs.val vs.val) d.tree.links.val ys := by
  let r := baseOf unitId g
  have room := fits.names
  obtain ⟨x,v,es,get,ok,_,count,original,_⟩ :=
    nodes (iterates d.tree.nodes) g.names g.nodes index (by omega) fits.nodes fits.forms
  let a := {g with names := x, nodes := v}
  obtain ⟨rows,_,step,_⟩ := rows_all (iterates d.tree.bundles) a fits.rows fits.items
  let b := {a with rows}
  obtain ⟨links,ls,next,last',pairs⟩ :=
    links_all (iterates d.tree.links) b fits.chains fits.links
  let c := {b with links}
  have space : x.words.val.length + Heads.weight d.tree.patterns.val ≤ Usize.max := by
    change x.words.val.length + headCount d ≤ Usize.max
    omega
  obtain ⟨z,placed,_,_,_,frame,_⟩ :=
    Heads.storeAll (r := r) (t := t) (d := d) (iterates d.tree.patterns) c ok space
      fits.patterns fits.heads
  unfold storeNodes at get
  unfold rowsAt at step
  unfold linksAt at next
  unfold Heads.store at placed
  simp only [r,c,b,a,baseOf] at get step next placed
  simp only [lower.append,core.slice.Slice.iter,get,step,next,placed,bind_ok,uncurry_apply_pair,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at run
  obtain ⟨u,put,run⟩ := returned run
  obtain ⟨_,set,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have first := scopes_arrays (r := r) (g := z) (h := u) (iterates d.tree.bodies) put
  have later := Growth.owners (r := r) (text := t) (tree := d.tree) (g := u)
    (it := enumerated d.tree.bodies) (iterates d.tree.bodies) (by simp [enumerated]) set
  refine ⟨Keeps.trans ?_ later.adds.preserved,?_,ls,?_,pairs⟩
  · rw [first.2.1,frame]
    exact Keeps.append es original
  · rw [later.levels,first.2.2,frame]
  rw [later.links,first.1,frame]
  exact last'

theorem appended_links {unitId reg} (index : Words.Indexed g.names)
    (fits : FitsTables unitId g t d) (run : lower.append unitId t d g = .ok (reg,h)) :
    ∃ ys, h.links.val = g.links.val ++ ys ∧
      List.Forall₂ (fun xs (vs : Vec graph.Link) =>
        List.Forall₂ (Link (baseOf unitId g)) xs.val vs.val) d.tree.links.val ys :=
  (appended_arrays index fits run).2.2

end RustM4.Configured.Absent
