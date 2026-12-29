import Proofs.M4.QuietWalk
import Proofs.M4.RowlessSites
import Proofs.M4.ResourceStart
import Proofs.M4.DeferredSites

/-! Initial loading with no eager request. New URL names and the pending
writes are both present in the actual graph on this path. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Loading

variable {g : graph.Graph} {root : graph.Instance} {n : graph.Names}

private theorem outside {atSite} (old : Outside {g with names := n} root atSite) :
    Outside g root atSite := by
  induction old with
  | first => exact .first
  | opened _ read rows mem ih => exact .opened ih read rows mem
  | output _ read kind rows mem ih => exact .output ih read kind rows mem
  | property _ read kind mem get ih => exact .property ih read kind mem get
  | block _ read term ih => exact .block ih read term
  | @inside i e xs m pos _ read terms mem keep ih =>
    have same : Ownership.children {g with names := n} e.term = Ownership.children g e.term := by
      cases e.term <;> rfl
    exact .inside ih read (same.symm.trans terms) mem keep

theorem clause_names {key} (rule : OnlyInClauses g root key) :
    OnlyInClauses {g with names := n} root key := by
  constructor
  · intro i e reach read
    obtain ⟨xs,terms⟩ := rule.operands i e (outside reach) read
    have same : Ownership.children {g with names := n} e.term = Ownership.children g e.term := by
      cases e.term <;> rfl
    exact ⟨xs,same.trans terms⟩
  exact fun i e f args callee reach => rule.absent i e f args callee (outside reach)

theorem loader_fields {settings table l arena}
    (made : modules.acquire.Loader.new g settings table = .ok (l,arena)) :
    l.directive = settings.directive ∧ l.capacity = settings.capacity ∧
    l.profile = settings.profile := by
  rw [modules.acquire.Loader.new] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨⟨_,_,_,_⟩,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact ⟨rfl,rfl,rfl⟩

structure Unfetched (g : graph.Graph) (s : modules.source.Modules) (h : graph.Graph) : Prop where
  requests : s.requests.val = []
  sources : s.sources.val = []
  splices : s.splices.val = []
  clauses : ∀ x ∈ s.deferred.val, ¬ Rowless g x.body
  flags : ∃ n, Words.Embeds g.names n ∧ Words.Indexed n ∧
    Flags {g with names := n} s.deferred.val h

theorem quiet_load {r p} {settings : modules.acquire.Settings}
    {table : modules.source.Inputs} {notes s h out}
    (zero : Ownership.containsRows g 0#usize []) (valid : Words.Indexed g.names)
    (room : g.names.words.val.length + Resources.count table.resources.val ≤ Usize.max)
    (why : settings.blocked = true ∨ ∀ i, r = some i → OnlyInClauses g i settings.directive)
    (run : modules.acquire.load g r p settings (some table) notes = .ok (s,h,out)) :
    Unfetched g s h := by
  obtain ⟨l,n,start,built⟩ := Resources.start (g := g) settings table valid room
  obtain ⟨cold,empty,before,_,_⟩ := Loading.initial start
  simp only [modules.acquire.load,start,bind_ok,uncurry_apply_pair] at run
  cases r with
  | none =>
    cases Result.ok_injective run
    refine ⟨built.requests,built.sources,built.splices,by simp [built.waiting],n,built.names,built.targets.names,?_⟩
    rw [built.waiting]
    exact .none
  | some i =>
    obtain ⟨v,disc,run⟩ := returned run
    obtain ⟨⟨u,_,_⟩,call,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨xs,get,stack,same⟩ := discovered empty disc
    have prior : v.state = l.state := by rw [same]
    have frozen : Cold v := by rw [same]; exact cold
    have skip : v.state.syntax_blocked = true ∨ Deferred xs.val := by
      rw [prior,built.blocked]
      refine why.imp_right (fun rule => deferred_sites ?_ get)
      rw [(loader_fields start).1]
      exact clause_names (rule i rfl)
    have writable := NoLoads.writable (g := {g with names := n}) zero get
    obtain ⟨quiet,ps,log,flags,safe⟩ :=
      quiet_walk frozen (by rw [prior,built.cancelled]) stack skip writable call
    rw [prior] at quiet log
    rw [built.waiting,List.nil_append] at log
    refine ⟨by rw [quiet.1,built.requests],by rw [quiet.2.1,built.sources],
      by rw [quiet.2.2.1,built.splices],?_,n,built.names,built.targets.names,?_⟩
    · rw [log]
      exact fun q mem emptyBody => safe q mem emptyBody.from_names
    rwa [log]

end RustM4.SourceImage
