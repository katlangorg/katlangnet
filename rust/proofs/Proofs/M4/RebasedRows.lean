import Proofs.M4.RebasedNodes

/-! Flat rows and comparison chains are separate collections. The
first operand of a comparison is held by the term, not its links. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {r : lower.Region}

private theorem rows_one {it : Iter raw.Node} {xs : List raw.Node} (tail : Rest it xs)
    (v : Vec graph.Node) (room : v.val.length + xs.length ≤ Usize.max)
    (ready : ∀ p ∈ xs, Room r.nodes p) :
    ∃ w ys, lower.Region.bundle_loop it r v = .ok w ∧ w.val = v.val ++ ys ∧
      List.Forall₂ (Edge r.nodes) xs ys := by
  induction xs generalizing it v with
  | nil =>
    rw [lower.Region.bundle_loop,exhausted tail,bind_ok]
    exact ⟨v,[],rfl,by simp,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at room
    obtain ⟨n,read,edge⟩ := node_at _ _ (ready p (by simp))
    obtain ⟨a,push,eq⟩ := RustM2.push v n (by omega)
    obtain ⟨w,ys,run,endAt,pairs⟩ := ih rest a (by simp [eq];omega)
      (fun _ m => ready _ (List.mem_cons_of_mem _ m))
    rw [lower.Region.bundle_loop,get]
    exact ⟨w,n::ys,by simp [read,push,run],by simp [endAt,eq],.cons edge pairs⟩

abbrev rowsAt (r : lower.Region) (it : Iter (Vec raw.Node)) (g : graph.Graph) :=
  lower.append_loop1 it g r.unit r.nodes r.bodies r.bundles r.patterns r.chains

theorem rows_all {it : Iter (Vec raw.Node)} {xs : List (Vec raw.Node)} (tail : Rest it xs)
    (g : graph.Graph) (room : g.rows.val.length + xs.length ≤ Usize.max)
    (ready : ∀ items ∈ xs, ∀ p ∈ items.val, Room r.nodes p) :
    ∃ w ys, rowsAt r it g = .ok {g with rows := w} ∧ w.val = g.rows.val ++ ys ∧
      List.Forall₂ (fun l (u : Vec graph.Node) => List.Forall₂ (Edge r.nodes) l.val u.val) xs ys := by
  induction xs generalizing it g with
  | nil =>
    rw [rowsAt,lower.append_loop1,exhausted tail,bind_ok]
    exact ⟨g.rows,[],rfl,by simp,.nil⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at room
    have contents : Rest ⟨alloc.vec.Vec.deref x,0⟩ x.val := by simp [Rest]
    obtain ⟨a,items,read,eq,relation⟩ := rows_one contents (alloc.vec.Vec.new _)
      (by simp) (ready x (by simp))
    simp at eq
    rw [←eq] at relation
    obtain ⟨b,push,next⟩ := RustM2.push g.rows a (by omega)
    obtain ⟨w,ys,run,final,pairs⟩ := ih rest {g with rows := b} (by simp [next];omega)
      (fun _ m => ready _ (List.mem_cons_of_mem _ m))
    refine ⟨w,a::ys,?_,by simp [final,next],.cons relation pairs⟩
    have one : lower.Region.bundle r (alloc.vec.Vec.deref x) g = .ok {g with rows := b} := by
      simp [lower.Region.bundle,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        read,push]
    unfold rowsAt at run ⊢
    rw [lower.append_loop1,get,bind_ok]
    simpa [one] using run

private theorem links_one {it : Iter raw.Link} {xs : List raw.Link} (tail : Rest it xs)
    (v : Vec graph.Link) (room : v.val.length + xs.length ≤ Usize.max)
    (ready : ∀ p ∈ xs, Room r.nodes p.operand) :
    ∃ w ys, lower.Region.links_loop it r v = .ok w ∧ w.val = v.val ++ ys ∧
      List.Forall₂ (Link r) xs ys := by
  induction xs generalizing it v with
  | nil =>
    rw [lower.Region.links_loop,exhausted tail,bind_ok]
    exact ⟨v,[],rfl,by simp,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at room
    obtain ⟨n,read,edge⟩ := node_at _ _ (ready p (by simp))
    obtain ⟨a,push,eq⟩ := RustM2.push v ⟨p.operator,n⟩ (by omega)
    obtain ⟨w,ys,run,endAt,pairs⟩ := ih rest a (by simp [eq];omega)
      (fun _ m => ready _ (List.mem_cons_of_mem _ m))
    rw [lower.Region.links_loop,get]
    exact ⟨w,⟨p.operator,n⟩::ys,by simp [read,push,run],by simp [endAt,eq],.cons ⟨rfl,edge⟩ pairs⟩

abbrev linksAt (r : lower.Region) (it : Iter (Vec raw.Link)) (g : graph.Graph) :=
  lower.append_loop2 it g r.unit r.nodes r.bodies r.bundles r.patterns r.chains

theorem links_all {it : Iter (Vec raw.Link)} {xs : List (Vec raw.Link)} (tail : Rest it xs)
    (g : graph.Graph) (room : g.links.val.length + xs.length ≤ Usize.max)
    (ready : ∀ items ∈ xs, ∀ p ∈ items.val, Room r.nodes p.operand) :
    ∃ w ys, linksAt r it g = .ok {g with links := w} ∧ w.val = g.links.val ++ ys ∧
      List.Forall₂ (fun l (u : Vec graph.Link) => List.Forall₂ (Link r) l.val u.val) xs ys := by
  induction xs generalizing it g with
  | nil =>
    rw [linksAt,lower.append_loop2,exhausted tail,bind_ok]
    exact ⟨g.links,[],rfl,by simp,.nil⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at room
    have contents : Rest ⟨alloc.vec.Vec.deref x,0⟩ x.val := by simp [Rest]
    obtain ⟨a,items,read,eq,relation⟩ := links_one contents (alloc.vec.Vec.new _)
      (by simp) (ready x (by simp))
    simp at eq
    rw [←eq] at relation
    obtain ⟨b,push,next⟩ := RustM2.push g.links a (by omega)
    obtain ⟨w,ys,run,final,pairs⟩ := ih rest {g with links := b} (by simp [next];omega)
      (fun _ m => ready _ (List.mem_cons_of_mem _ m))
    refine ⟨w,a::ys,?_,by simp [final,next],.cons relation pairs⟩
    have one : lower.Region.links r (alloc.vec.Vec.deref x) g = .ok {g with links := b} := by
      simp [lower.Region.links,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        read,push]
    unfold linksAt at run ⊢
    rw [lower.append_loop2,get,bind_ok]
    simpa [one] using run

end RustM4.Lowering
