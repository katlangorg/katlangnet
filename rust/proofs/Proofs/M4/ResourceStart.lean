import Proofs.M4.ResourceTable
import Proofs.M4.ResourceLookup

/-! The enabled loader starts with one entry per actual resource,
including a cold cache slot for duplicates. A canonical spelling and
an alias have identical lookup semantics. -/

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel RustM2

private theorem cap (a b : Usize) :
    ∃ c, modules.source.cap a b = .ok c ∧ c.val = min a.val b.val := by
  rw [modules.source.cap]
  split
  · rename_i less
    rw [UScalar.lt_equiv] at less
    exact ⟨_,rfl,(min_eq_left (le_of_lt less)).symm⟩
  · rename_i more
    rw [UScalar.lt_equiv] at more
    exact ⟨_,rfl,(min_eq_right (le_of_not_gt more)).symm⟩

theorem limits (l : modules.source.Limits) :
    ∃ b, modules.source.Limits.bounded l = .ok b ∧
      b.depth.val = min l.depth.val 64 ∧ b.count.val = min l.count.val 256 ∧
      b.aggregate.val = min l.aggregate.val 8388608 := by
  obtain ⟨_,d,depth⟩ := cap l.depth 64#usize
  obtain ⟨_,c,amount⟩ := cap l.count 256#usize
  obtain ⟨_,a,size⟩ := cap l.aggregate 8388608#usize
  simp only [modules.source.Limits.bounded,modules.source.Limits.standard,d,c,a,bind_ok]
  exact ⟨_,rfl,depth,amount,size⟩

structure Built (g : graph.Graph) (settings : modules.acquire.Settings)
    (table : modules.source.Inputs) (l : modules.acquire.Loader) (n : graph.Names) : Prop where
  names : Words.Embeds g.names n
  words : n.words.val.length ≤ g.names.words.val.length + count table.resources.val
  targets : Complete n l.targets table.resources.val
  active : l.active.val = List.replicate table.resources.val.length false
  cached : l.cached.val = List.replicate table.resources.val.length none
  requests : l.state.requests.val = []
  sources : l.state.sources.val = []
  splices : l.state.splices.val = []
  waiting : l.state.deferred.val = []
  blocked : l.state.syntax_blocked = settings.blocked
  aggregate : l.state.aggregate = settings.length
  missing : l.state.missing = false
  cancelled : l.state.cancelled = false
  depth : l.limits.depth.val = min table.limits.depth.val 64
  amount : l.limits.count.val = min table.limits.count.val 256
  size : l.limits.aggregate.val = min table.limits.aggregate.val 8388608

theorem start {g : graph.Graph} (settings : modules.acquire.Settings)
    (table : modules.source.Inputs) (valid : Words.Indexed g.names)
    (room : g.names.words.val.length + count table.resources.val ≤ Usize.max) :
    ∃ l n, modules.acquire.Loader.new g settings table = .ok (l,{g with names := n}) ∧
      Built g settings table l n := by
  obtain ⟨tab,first,ok,nil,no⟩ := Ownership.empty Target
  have cold : Complete g.names tab [] := by
    refine ⟨⟨valid,ok,?_⟩,by simp [Asked]⟩
    intro k z seen
    cases (no k 0#usize z).mpr seen
  obtain ⟨n,t,a,c,run,final,embed,bound,_,flags,cached⟩ :=
    populate (g := g) (it := Lowering.enumerated table.resources)
      (active := alloc.vec.Vec.new _) (cache := alloc.vec.Vec.new _) cold
      (Lowering.iterates _) rfl rfl rfl (by simp) room (by rw [nil];simp;omega)
  obtain ⟨_,bounded,depth,amount,size⟩ := limits table.limits
  simp only [List.nil_append] at final flags cached
  unfold Lowering.enumerated at run
  simp only [modules.acquire.Loader.new,first,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,run,bounded,walk.Pending.new,
    modules.source.Modules.new,bind_ok,uncurry_apply_pair]
  exact ⟨_,n,rfl,embed,bound,final,flags,cached,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    depth,amount,size⟩

end RustM4.SourceImage.Resources
