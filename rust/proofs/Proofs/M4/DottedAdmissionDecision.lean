import Proofs.M4.DottedAdmissionDepth
import Proofs.M4.DottedAdmissionRules

/-! No handle, preflight, declaration, duplicate, local-rule or source
limit refusal remains. Expose the actual initialized and final meter
for the remaining work and storage question. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

open Structural Admit.Walk

variable {z : Size} {block : Bool} {s : host.Submission} {g : graph.Graph}

private theorem unique_fields {ms xs}
    (pairs : List.Forall₂ (Holds g.members.val) xs ms) :
    ((ms.filterMap (site g)).map (fun p => p.word.val)) = xs.map Prod.fst := by
  induction pairs with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨p,get,word,_⟩ := h
    simp only [List.filterMap_cons,site,get,Option.map_some,List.map_cons,word]
    exact congrArg (List.cons _) ih

private theorem unique_names {ps : List Duplicate.Site} {seen : List graph.Name}
    (one : (ps.map (fun x => x.word.val)).Nodup)
    (fresh : ∀ x ∈ ps, x.word ∉ seen) : Duplicate.second ps seen = none := by
  induction ps generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    rw [Duplicate.second,ite_eq_right (fresh _ List.mem_cons_self)]
    rw [List.map_cons,List.nodup_cons] at one
    apply ih one.2
    intro x h hx
    rcases List.mem_cons.mp hx with same|old
    · exact one.1 (List.mem_map.mpr ⟨x,h,congrArg (fun k : graph.Name => k.val) same⟩)
    exact fresh _ (List.mem_cons_of_mem _ h) old

theorem no_duplicate (h : familyChart z block s) (p : Part) : sameLevel s.arena p = none := by
  unfold sameLevel Duplicate.candidate
  suffices one : (((group s.arena p).filterMap (site s.arena)).map (fun v => v.word.val)).Nodup by
    rw [unique_names one (by simp)]
    rfl
  unfold group
  cases stored s.arena p with
  | none => exact .nil
  | some i =>
    cases get : s.arena.bodies.val[i.val]? with
    | none => simp [get]
    | some b =>
      obtain ⟨xs,items,pairs⟩ := (h.scopes _ _ get).fields
      simpa only [Option.bind_some,get,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,unique_fields pairs] using items.unique

private theorem identity_at (h : familyChart z block s) {p : Part} {a : Step}
    (read : Admit.Walk.written s.arena p = some a) : p = .Body a.1 ∧ a.2.val = a.1.val + 1 := by
  cases p <;> try contradiction
  case Body i =>
    unfold Admit.Walk.written at read
    cases get : s.arena.bodies.val[i.val]? with
    | none => simp [get] at read
    | some b =>
      simp only [get,Option.bind_eq_bind,Option.bind_some] at read
      split at read <;> try contradiction
      cases Option.some.inj read
      exact ⟨rfl,(h.scopes _ _ get).stamp⟩

theorem distinct (h : familyChart z block s) {xs : List Part} (one : xs.Nodup) :
    (stamps s.arena xs).Nodup := by
  unfold stamps
  induction xs with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.nodup_cons] at one
    rw [List.filterMap_cons]
    cases hit : Admit.Walk.written s.arena p with
    | none => exact ih one.2
    | some a =>
      refine List.nodup_cons.mpr ⟨?_,ih one.2⟩
      intro dup
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp dup
      obtain ⟨q,mem,get⟩ := List.mem_filterMap.mp hb
      obtain ⟨atP,stamp⟩ := identity_at h hit
      obtain ⟨atQ,stamp'⟩ := identity_at h get
      rw [eq] at stamp'
      have same : a.1 = b.1 := UScalar.eq_of_val_eq (by omega)
      exact one.1 (by rwa [atP,same,←atQ])

/-- Evidence on the production graph that survives a successful prefix.
The order, validation call and meter all belong to this submission. -/
structure Checked (z : Size) (block : Bool) (s : host.Submission) (e : host.Entry)
    (v : admission.Verdict) (st : admission.order.Order) : Prop where
  graphInfo : familyChart z block s
  root : entry z.count z.depth block e
  order : admission.order.declarations s.arena (Admit.start e) = .ok st
  check : admission.validation.check s.arena st (Admit.start e) = .ok v
  trace : Measured s.arena st (Admit.start e) v
  limits : Limits s.arena v
  graph : ∃ d, Admit.Walk.Table s.arena d ∧ Admit.start e ∈ d.nodes
  stock : Stocked s.arena s.arena.names.words.val.length
  verdict : v = .Admitted ∨ ∃ stop, v = .Limit stop

theorem checked {e ids qs a v} (h : familyChart z block s)
    (start : entry z.count z.depth block e)
    (calls : Calls qs ids s) (small : Host.Compact s) (len : s.arena.names.words.val.length < Usize.max)
    (run : host.submit s e = .ok ⟨g,a,e,v⟩) :
    g = s.arena ∧ a = s.access ∧ ∃ st, Checked z block s e v st := by
  have zero := congrArg Prod.snd calls.built.ready.1
  obtain ⟨g',a',pack,_,route⟩ :=
    Host.Storage.from_builder calls.built small.registration small.layout e
  rw [h.parents] at pack
  cases pack
  rcases route with ⟨bad,_⟩|⟨good,d,_,layout,_,here,_,_,cases'⟩
  · exact (bad (familyChart.valid h start)).elim
  rcases cases' with ⟨bad,_⟩|⟨_,ps,_,tokens,scan,next⟩
  · exact (bad (preflight h layout start here)).elim
  obtain ⟨b,st,table,atRoot,_,_,read,seq,_⟩ := scan small.scan
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have done := (withoutCopies (acc := alloc.vec.Vec.deref s.access)
    (tokens small.tokens zero) read seq tour (distinct h one)).1
      (List.findSome?_eq_none_iff.mpr (fun p _ => no_duplicate h p))
  have groups : 2 * s.arena.patterns.val.length < Usize.max := by
    rw [h.patterns]
    have := RustM2.room
    simp only [List.length_cons,List.length_nil]
    omega
  obtain ⟨w,check,limits,trace,sem⟩ := measured_stage (e := e) table atRoot read
    good.2.2.2.2.2.1 (fun x mem => (good.2.2.2.2.2.2.1 x mem).2.1) groups len
  rw [next,done,check,bind_ok] at run
  cases Result.ok_injective run
  have stock : Stocked s.arena s.arena.names.words.val.length := by
    refine ⟨⟨len,groups⟩,fun x mem => (good.2.2.2.2.2.2.1 x mem).2.1,?_⟩
    simp [h.patterns]
  refine ⟨rfl,rfl,st,h,start,read,check,trace,limits,⟨_,table,atRoot⟩,stock,?_⟩
  rcases sem with ⟨⟨_,reason,_,_,eq⟩,_⟩|⟨_,_,rules⟩
  · exact .inr ⟨reason,eq⟩
  exact .inl (judges h rules)

theorem family_checked {count depth uses block} (domain : Family count depth uses)
    {qs e ids s g a v}
    (pairs : List.Forall₂ matchesWrite (Dotted.requests count depth uses block) qs)
    (start : entry count depth block e) (calls : Calls qs ids s)
    (run : host.submit s e = .ok ⟨g,a,e,v⟩) :
    g = s.arena ∧ a = s.access ∧ ∃ st, Checked ⟨count,depth,uses,domain⟩ block s e v st := by
  obtain ⟨rs,_,js,t,_,_,_,words,_,room,_,invoked,record,_⟩ := submitted block domain
  cases Dotted.unique pairs words
  obtain ⟨rfl,rfl⟩ := calls.unique invoked
  have chart := Chart.of_record (Script.complete ⟨count,depth,uses,domain⟩ block) pairs record
  have bound := record.bounded.words
  exact checked chart start calls (record.bounded.compact room)
    (by unfold Room at room; omega) run

end RustM4.HostRules.DottedAdmission
