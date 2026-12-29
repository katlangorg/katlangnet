import Proofs.M4.RegionUnion

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

/-- A non-body part may reuse a child list if every nonempty child list
has the very same index. List contents need not be compared. -/
def combine (i j : Usize) (b : Bool) : Usize × Bool :=
  if i = 0#usize then (j,b)
  else if j ≠ 0#usize ∧ j ≠ i then (i,true) else (i,b)

private theorem pair (i j : Usize) (b : Bool) :
    (if i = 0#usize then Result.ok (j,b)
     else do
       let fresh ← if j != 0#usize then
         if j != i then Result.ok true else .ok b
         else .ok b
       .ok (i,fresh)) = .ok (combine i j b) := by
  by_cases a : i = 0#usize
  · simp [combine,a]
  by_cases z : j = 0#usize
  · simp [combine,a,z]
  by_cases same : j = i <;> simp [combine,a,z,same]

private theorem combine_lists (ok : Storage g d root r xs) {i j : Usize}
    {as' bs : List graph.Name} (h : Row r i as') (k : Row r j bs)
    (left : ∀ n ∈ as', Used g d root n) (right : ∀ n ∈ bs, Used g d root n) (b : Bool) :
    ∃ cs, Row r (combine i j b).1 cs ∧ (∀ n ∈ cs, Used g d root n) ∧
      ((combine i j b).2 = false → b = false ∧ as' ⊆ cs ∧ bs ⊆ cs) := by
  by_cases a : i = 0#usize
  · subst i
    have empty := h.same ok.zero
    exact ⟨bs,by simpa [combine] using k,right,by simp [combine,empty]⟩
  by_cases z : j = 0#usize
  · subst j
    have empty := k.same ok.zero
    exact ⟨as',by simpa [combine,a] using h,left,by simp [combine,a,empty]⟩
  by_cases same : j = i
  · subst j
    have eq := k.same h
    exact ⟨as',by simpa [combine,a] using h,left,by simp [combine,a,eq]⟩
  exact ⟨as',by simpa [combine,a,z,same] using h,left,by simp [combine,a,z,same]⟩

theorem scan (table : Table g d) (here : p ∈ d.nodes) (ok : Storage g d root r xs)
    {es : List Arc} {i held : Usize} (all : ∀ e ∈ es, e.part ∈ xs)
    (tail : (d.children p).drop i.val = es) (lim : i.val ≤ (d.children p).length)
    (row : Row r held ns) (src : ∀ a ∈ ns, Used g d root a) (b : Bool) :
    ∃ k many vs, admission.regions.Regions.below_loop r g p held b i = .ok (k,many) ∧
      Row r k vs ∧ (∀ n ∈ vs, Used g d root n) ∧
      (many = false → b = false ∧ ns ⊆ vs ∧ ∀ e ∈ es, ∀ n, Free r e.part n → n ∈ vs) ∧
      (∀ n ∈ vs, n ∈ ns ∨ ∃ e ∈ es, Free r e.part n) := by
  induction es generalizing i held ns b with
  | nil =>
    have last : (d.children p)[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    refine ⟨held,b,ns,?_,row,src,by simp,fun _ a => .inl a⟩
    rw [admission.regions.Regions.below_loop,child (table.read _ here),last,bind_ok]
  | cons e es ih =>
    have gt : i.val < (d.children p).length := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [List.drop_eq_getElem_cons gt] at tail
    obtain ⟨hd,tl⟩ := List.cons.inj tail
    have get : (d.children p)[i.val]? = some e := by simp [gt,hd]
    obtain ⟨j,ls,read,valid⟩ := ok.source _ (all _ List.mem_cons_self)
    obtain ⟨cs,link,used,step⟩ := combine_lists ok row read.2 src valid b
    have either : cs = ns ∨ cs = ls := by
      by_cases zero : held = 0#usize
      · have same : Row r j cs := by simpa [combine,zero] using link
        exact .inr (same.same read.2)
      have same : Row r held cs := by
        unfold combine at link
        rw [ite_eq_right zero] at link
        split at link <;> exact link
      exact .inl (same.same row)
    let pos := core.num.Usize.saturating_add i 1#usize
    have inc : pos.val = i.val + 1 := RustM3.add_val _ _ (by
      have := table.bounded _ here
      simp
      omega)
    obtain ⟨k,many,vs,run,final,src',exact',back⟩ := ih (i := pos)
      (fun a mem => all a (List.mem_cons_of_mem _ mem)) (by rwa [inc]) (by omega)
      link used (combine held j b).2
    refine ⟨k,many,vs,?_,final,src',?_,?_⟩
    · rw [admission.regions.Regions.below_loop,child (table.read _ here),get,bind_ok]
      simp only [read.place ok.ok,bind_ok,pair,lift]
      cases eq : combine held j b
      rw [eq] at run
      exact run
    · intro one
      obtain ⟨single,sub,after⟩ := exact' one
      obtain ⟨first,left,right⟩ := step single
      refine ⟨first,List.Subset.trans left sub,?_⟩
      intro a mem n use
      rcases List.mem_cons.mp mem with rfl|old
      · exact sub (right ((read.free ok.ok).mp use))
      exact after a old n use
    intro n mem
    rcases back n mem with earlier|⟨c,hit,used⟩
    · rcases either with eq|eq
      · exact .inl (eq ▸ earlier)
      exact .inr ⟨e,List.mem_cons_self,(read.free ok.ok).mpr (eq ▸ earlier)⟩
    exact .inr ⟨c,List.mem_cons_of_mem _ hit,used⟩

theorem below (table : Table g d) (sv : Surveyed g d root s)
    {links : Aliases} (tracked : Tracks g links) (here : OpenAt d root p)
    (plain : ∀ i, p ≠ .Body i) (relevant : Relevant g p)
    (ok : Storage g d root r xs) (short : xs.length ≤ d.nodes.length)
    (all : ∀ e ∈ d.children p, e.part ∈ xs) (m : Meter) :
    ∃ k t w, admission.regions.Regions.below r g s links p m = .ok (k,t,w) ∧
      Collected g d root r p m k t w := by
  obtain ⟨k,b,vs,run,row,src,seen,back⟩ := scan table here.1 ok (i := 0#usize) all
    (by simp) (by simp) ok.zero (by simp) false
  rw [admission.regions.Regions.below,run,bind_ok,uncurry_apply_pair]
  cases b with
  | true => exact union table sv tracked here relevant ok short all m
  | false =>
    refine ⟨k,r,m,rfl,.refl _,rfl,rfl,by omega,fun h => h,vs,row,src,?_,?_⟩
    · rintro _ _ n (⟨i,_,eq,_⟩|⟨e,mem,hit⟩)
      · exact (plain i eq).elim
      exact .inl ((seen rfl).2.2 _ mem n hit)
    intro _ n mem
    refine ⟨relevant,?_,.inr ((back n mem).resolve_left (by simp))⟩
    rintro ⟨i,atLevel,_⟩
    cases p <;> simp [level] at atLevel
    exact plain _ rfl

end RustM4.HostRules.Regions
