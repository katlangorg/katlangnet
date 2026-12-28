import Proofs.M4.Place

/-! All head positions of the document in one pass. The proof of the
final addresses does not assume that groups point at distinct lists. -/

namespace RustM4.Heads

open Aeneas.Std katlang_kernel RustM2 Words

abbrev RawLists := List (Vec raw.Pattern)

def weight (ps : RawLists) : Nat := (ps.map fun v => v.val.length).sum

abbrev store (r : lower.Region) (t : Slice U16) (d : raw.Document)
    (it : Iter (Vec raw.Pattern)) (g : graph.Graph) :=
  lower.append_loop3 it t d.tokens d.numbers d.tree.nodes d.tree.bundles d.tree.links
    d.tree.bodies d.tree.patterns d.tree.groups d.root d.diagnostics d.first_reserved d.height
    g r.unit r.nodes r.bodies r.bundles r.patterns r.chains

variable {r : lower.Region} {t : Slice U16} {d : raw.Document}

theorem storeAll {it : Iter (Vec raw.Pattern)} {xs : RawLists} (tail : Rest it xs)
    (g : graph.Graph) (index : Indexed g.names)
    (names : g.names.words.val.length + weight xs ≤ Usize.max)
    (space : g.patterns.val.length + xs.length ≤ Usize.max)
    (ready : ∀ ps ∈ xs, ∀ p ∈ ps.val, Present r t d p) :
    ∃ u, store r t d it g = .ok u ∧ Indexed u.names ∧ Embeds g.names u.names ∧
      u.names.words.val.length ≤ g.names.words.val.length + weight xs ∧
      u = {g with names := u.names, patterns := u.patterns} ∧
      u.patterns.val.length = g.patterns.val.length + xs.length ∧
      (∀ j, j < g.patterns.val.length → u.patterns.val[j]? = g.patterns.val[j]?) ∧
      ∀ (i : Nat) ps, xs[i]? = some ps →
        ∃ (id : graph.Patterns), ∃ qs, id.val = g.patterns.val.length + i ∧
          u.patterns.val[id.val]? = some qs ∧ Placed r t d u.names id 0 ps.val qs.val := by
  induction xs generalizing it g with
  | nil =>
    rw [store,lower.append_loop3,exhausted tail,bind_ok]
    exact ⟨g,rfl,index,Embeds.refl _,by simp [weight],rfl,by simp,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have load : weight (p::ps) = p.val.length + weight ps := by simp [weight]
    rw [load] at names ⊢
    rw [List.length_cons] at space
    have source : ∀ a ∈ (alloc.vec.Vec.deref p).val, Present r t d a := by
      rw [deref_val]
      exact ready p (by simp)
    obtain ⟨id,qs,v,run,ok,ext,len,pos,items,same,first⟩ :=
      oneList g (alloc.vec.Vec.deref p) index (by rw [deref_val];omega) (by omega) source
    rw [deref_val] at len first
    obtain ⟨u,done,valid,e,upper,keep,eq,prior,done'⟩ :=
      ih rest v ok (by omega) (by simp [items];omega)
        (fun _ m => ready _ (List.mem_cons_of_mem _ m))
    have step : v.patterns.val.length = g.patterns.val.length + 1 := by simp [items]
    refine ⟨u,?_,valid,ext.trans e,by omega,?_,by rw [List.length_cons];omega,?_,?_⟩
    · unfold store at done ⊢
      rw [lower.append_loop3,get,bind_ok]
      simpa [run] using done
    · rw [keep,same]
    · intro k lt
      rw [prior k (by omega),items,List.getElem?_append_left lt]
    · intro i a read
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at read
        subst a
        exact ⟨id,qs,by omega,by rw [prior _ (by omega),items,pos];simp,first.later e⟩
      | succ i =>
        obtain ⟨key,w,atKey,atList,correct⟩ := done' i a read
        exact ⟨key,w,by omega,atList,correct⟩

theorem installed (g : graph.Graph) (index : Indexed g.names)
    (base : r.patterns.val = g.patterns.val.length)
    (names : g.names.words.val.length + weight d.tree.patterns.val ≤ Usize.max)
    (space : g.patterns.val.length + d.tree.patterns.val.length ≤ Usize.max)
    (ready : ∀ ps ∈ d.tree.patterns.val, ∀ p ∈ ps.val, Present r t d p) :
    ∃ u, store r t d ⟨alloc.vec.Vec.deref d.tree.patterns,0⟩ g = .ok u ∧
      Indexed u.names ∧ Embeds g.names u.names ∧
      u.names.words.val.length ≤ g.names.words.val.length + weight d.tree.patterns.val ∧
      u = {g with names := u.names, patterns := u.patterns} ∧
      u.patterns.val.length = g.patterns.val.length + d.tree.patterns.val.length ∧ Installed r t d u := by
  have rest : Rest ⟨alloc.vec.Vec.deref d.tree.patterns,0⟩ d.tree.patterns.val := by simp [Rest]
  obtain ⟨u,run,ok,e,size,same,count,_,all⟩ := storeAll rest g index names space ready
  exact ⟨u,run,ok,e,size,same,count,by simpa only [Installed,base] using all⟩

end RustM4.Heads
