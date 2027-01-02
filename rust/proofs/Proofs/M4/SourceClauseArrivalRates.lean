import Proofs.M4.SourceClauseArrivalWeights

/-! Reprice exactly one vector. New vectors and vectors still being filled have no incoming group edge. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

def Flat (g : graph.Graph) (i : Nat) := ∃ v, g.patterns.val[i]? = some v ∧ children v.val = []

theorem Flat.keep (old : Flat g i) (kept : g.patterns.val <+: h.patterns.val) : Flat h i := by
  obtain ⟨_,read,none⟩ := old
  exact ⟨_,Clauses.CopyWalk.at_old kept read,none⟩

structure More (g : graph.Graph) (w : Nat → Nat) (h : graph.Graph) (u : Nat → Nat) : Prop where
  length : g.patterns.val.length ≤ h.patterns.val.length
  mass : Nesting.mass g ≤ Nesting.mass h
  prior : ∀ i, i < g.patterns.val.length → u i = w i
  flat : ∀ i, Flat g i → Flat h i

theorem More.refl (g w) : More g w g w := ⟨le_rfl,le_rfl,fun _ _ => rfl,fun _ => id⟩

theorem More.trans {f} (one : More g w h u) (two : More h u a f) : More g w a f :=
  ⟨one.length.trans two.length,one.mass.trans two.mass,
    fun i low => (two.prior _ (low.trans_le one.length)).trans (one.prior i low),
    fun i ok => two.flat i (one.flat i ok)⟩

theorem Links.move {P} (old : Links g w O ps) (len : g.patterns.val.length ≤ h.patterns.val.length)
    (bigger : mass g ≤ mass h)
    (keep : ∀ j, Link g w O j → u j = w j ∧ j ∉ P) :
    Links h u P ps ∧ weight u ps = weight w ps := by
  refine ⟨fun j hit => ?_,?_⟩
  · have link := old j hit
    obtain ⟨eq,free⟩ := keep j link
    exact ⟨link.1.trans_le len,free,eq ▸ link.2.2.trans bigger⟩
  unfold weight total
  rw [List.map_congr_left (l := children ps) (f := u) (g := w)
    (fun j hit => (keep j (old j hit)).1)]

theorem Links.more (old : Links g w O ps) (steps : More g w h u) :
    Links h u O ps ∧ weight u ps = weight w ps :=
  old.move steps.length steps.mass fun _ link => ⟨steps.prior _ link.1,link.2.1⟩

theorem grown (put : graph.Graph.signature g v = .ok (k,h)) :
    ∃ z, h.patterns.val = g.patterns.val ++ [z] ∧ k.val = g.patterns.val.length ∧
      z.val.length = v.val.length ∧ children z.val = children v.val := by
  obtain ⟨z,_,at_,rows,pairs⟩ := Host.Shape.signed put
  exact ⟨z,rows,at_,pairs.length_eq.symm,
    (prior% ForestSigns Configured.Absent.Forest.alike) pairs⟩

theorem Rates.signed {P} (r : Rates g w O) (ps : Links g w O v.val)
    (put : graph.Graph.signature g v = .ok (k,h))
    (open_ : ∀ i ∈ P, i ∈ O ∨ g.patterns.val.length ≤ i) :
    ∃ u, Rates h u P ∧ More g w h u ∧ u k.val = weight w v.val ∧
      k.val = g.patterns.val.length ∧ mass h = mass g + v.val.length := by
  obtain ⟨z,rows,at_,length,kids⟩ := grown put
  have count : h.patterns.val.length = g.patterns.val.length + 1 := by simp [rows]
  have size : mass h = mass g + v.val.length := by simp [mass,rows,length]
  have eq : weight w z.val = weight w v.val := by rw [weight,kids,length]; rfl
  let u := fun i => if i = k.val then weight w v.val else w i
  have keep : More g w h u := ⟨by omega,by omega,fun i low => ite_eq_right (by omega),
    fun _ ok => ok.keep ⟨_,rows.symm⟩⟩
  have step : ∀ {xs}, Links g w O xs → Links h u P xs ∧ weight u xs = weight w xs :=
    fun prev => prev.move keep.length keep.mass fun i ok =>
      ⟨keep.prior _ ok.1,fun mem => (open_ i mem).elim ok.2.1 (not_le.mpr ok.1)⟩
  have new := step (xs := z.val) (by rwa [Links,kids])
  refine ⟨u,⟨?_,?_⟩,keep,by simp [u],at_,size⟩
  · intro j y get
    rw [rows] at get
    by_cases low : j < g.patterns.val.length
    · rw [List.getElem?_append_left low] at get
      rw [keep.prior _ low,(step (r.links y (List.mem_of_getElem? get))).2]
      exact r.measured j y get
    have := (List.getElem?_eq_some_iff.mp get).choose
    rw [List.length_append,List.length_singleton] at this
    obtain rfl : j = k.val := by omega
    rw [at_,List.getElem?_append_right le_rfl,Nat.sub_self] at get
    cases get
    rw [new.2,eq]
    simp [u]
  intro y hit
  rw [rows,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact (step (r.links y hit)).1
  exact new.1

theorem Rates.add (r : Rates g w []) (ps : Links g w [] v.val)
    (put : graph.Graph.signature g v = .ok (k,h)) :
    ∃ u, Rates h u [] ∧ More g w h u ∧ u k.val = weight w v.val := by
  obtain ⟨u,next,move,eq,_⟩ := r.signed (P := []) ps put (by simp)
  exact ⟨u,next,move,eq⟩

private theorem twin_fields (pair : List.Forall₂ Twin ps qs) : children qs = children ps := by
  induction pair with
  | nil => rfl
  | cons head _ ih => simp only [children,List.filterMap_cons,head.1] at ih ⊢; rw [ih]

theorem Rates.eased (r : Rates g w O) (read : g.patterns.val[i]? = some v)
    (e : Eased g i v h) : Rates h w O ∧ More g w h w := by
  have each : ∀ (j : Nat) y, h.patterns.val[j]? = some y → ∃ x, g.patterns.val[j]? = some x ∧
      y.val.length = x.val.length ∧ children y.val = children x.val := by
    intro j y at_
    by_cases same : j = i
    · subst j
      obtain ⟨z,get,pairs⟩ := e.twins
      cases Option.some.inj (get.symm.trans at_)
      exact ⟨v,read,pairs.length_eq.symm,twin_fields pairs⟩
    have low := (List.getElem?_eq_some_iff.mp at_).choose
    rw [e.count] at low
    have old := List.getElem?_eq_getElem low
    cases Option.some.inj ((e.kept _ _ same old).symm.trans at_)
    exact ⟨_,old,rfl,rfl⟩
  have fields : h.patterns.val.map (·.val.length) = g.patterns.val.map (·.val.length) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map,List.getElem?_map]
    cases hit : h.patterns.val[j]? with
    | none =>
      rw [List.getElem?_eq_none (by rw [← e.count]; exact List.getElem?_eq_none_iff.mp hit)]
    | some y =>
      obtain ⟨_,old,len,_⟩ := each j y hit
      simp only [old,Option.map_some,len]
  have more : More g w h w := ⟨e.count.ge,(congrArg List.sum fields).ge,fun _ _ => rfl,by
    rintro j ⟨x,get,nil⟩
    have low : j < h.patterns.val.length := by rw [e.count]; exact (List.getElem?_eq_some_iff.mp get).choose
    have at_ := List.getElem?_eq_getElem low
    obtain ⟨_,old,_,kids⟩ := each j _ at_
    cases Option.some.inj (get.symm.trans old)
    exact ⟨_,at_,kids.trans nil⟩⟩
  refine ⟨⟨fun j y at_ => ?_,fun y mem => ?_⟩,more⟩
  · obtain ⟨x,hit,len,kids⟩ := each j y at_
    rw [r.measured j x hit,weight,weight,len,kids]
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨x,hit,_,kids⟩ := each j y get
  rw [Links,kids]
  exact ((r.links x (List.mem_of_getElem? hit)).more more).1

end RustM4.Configured.SourceClauseArrival.Nesting
