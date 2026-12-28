import Proofs.M4.HostLayout
import Proofs.M4.HostSubmission
import Proofs.M4.HostBuilder
import Proofs.M4.HostDescription
import Proofs.M4.AssignedRefusal
import Proofs.M4.RegisteredOrder
import Proofs.M4.HostStage
import Proofs.M4.HostUnique
import Relations.M4.Obligations

/-! No assumption about a computed table, ordering, preflight or
admission result. The successful branch names the exact graph and
first-encounter parent sequence passed to post-identification checks. -/

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural

theorem passage {s} (fresh : Registered s)
    (fits : Registration.Fits s.arena s.access s.parents.val)
    (stored : Stored s.arena) (room : Space s.arena s.parents.val) (e : host.Entry) :
    HostRoute s e := by
  obtain ⟨g,a,packedAt,maps,first⟩ := packed_submission fresh fits e
  refine ⟨g,a,packedAt,maps,?_⟩
  rcases first with bad|⟨good,enter⟩
  · exact .inl bad
  obtain ⟨safe,slots,len⟩ := packed packedAt stored room
  obtain ⟨t,here⟩ := tables good.2 safe slots len
  obtain ⟨d,r,layout,spec,vs,nodes,edges⟩ := describe t
  have start : Admit.start e ∈ d.nodes := by rw [vs,within];exact here
  refine .inr ⟨good,d,r,layout,spec,start,nodes,edges,?_⟩
  by_cases ok : Below d (Admit.start e) 300
  · obtain ⟨ps,order,run⟩ := ParentGraph.public_prefix layout start spec
      (by rw [nodes];exact start) ok maps.2 (alloc.vec.Vec.deref a)
    have tokens := checked_levels fresh packedAt maps good layout spec start nodes edges ok order
    have next : host.submit s e = Aeneas.Std.bind
        (admission.identified g (alloc.vec.Vec.deref a) e (alloc.vec.Vec.deref ps))
        (fun v => .ok ⟨g,a,e,v⟩) := by
      rw [enter,run]
      cases admission.identified g (alloc.vec.Vec.deref a) e (alloc.vec.Vec.deref ps) <;> simp
    refine .inr ⟨ok,ps,order,tokens,?_,next⟩
    intro scan
    obtain ⟨b,st,table,atRoot,unique,domain,read,seq⟩ :=
      registered_order fresh packedAt good t layout spec start vs nodes edges ok scan
    refine ⟨b,st,table,atRoot,unique,domain,read,seq,?_⟩
    have last (space : g.names.words.val.length < Usize.max) :
        ∃ v, admission.validation.check g st (Admit.start e) = .ok v ∧
          HostRules.Limits g v ∧ (HostRules.Stopped g e v ∨ HostRules.Validated g b e v) := by
      refine HostRules.stage table atRoot read good.2.2.2.2.2.1
        (fun x mem => (good.2.2.2.2.2.2.1 x mem).2.1) ?_ space
      have := slots.slots
      simp only [cells] at this
      omega
    have bill (v : admission.Verdict)
        (run : admission.validation.check g st (Admit.start e) = .ok v)
        (data : HostRules.DataRoot g (Admit.start e)) : HostRules.PlainResult g (Admit.start e) v :=
      (HostRules.plain_iff table atRoot data v).mpr
        ⟨st,read,run⟩
    intro words zero
    constructor
    swap
    · intro capacity
      obtain ⟨c,compare,choice⟩ := Written.Keys.firstConflict table capacity atRoot seq
      refine ⟨c,choice,?_⟩
      cases c with
      | some diff =>
        obtain ⟨loc,blame,stop⟩ := Written.Keys.refused table atRoot (tokens words zero) read compare choice
        exact ⟨loc,blame,by rw [next,stop,bind_ok]⟩
      | none =>
        intro xs trace
        obtain ⟨clear,error⟩ := Written.Keys.noDeclaration seq (tokens words zero) read compare trace
        constructor
        · intro noName space
          obtain ⟨v,go,limits,valid⟩ := last space
          exact ⟨v,limits,valid.imp_right (fun ok => ⟨ok,fun w other => HostRules.validated_same other ok⟩),bill v go,
            by rw [next,clear noName,go,bind_ok]⟩
        intro m hit
        obtain ⟨p,get,stop⟩ := error m hit
        exact ⟨p,get,by rw [next,stop,bind_ok]⟩
    intro xs trace distinct
    obtain ⟨clear,error⟩ := Admit.Walk.withoutCopies (acc := alloc.vec.Vec.deref a)
      (tokens words zero) read seq trace distinct
    constructor
    · intro noName space
      obtain ⟨v,go,limits,valid⟩ := last space
      exact ⟨v,limits,valid.imp_right (fun ok => ⟨ok,fun w other => HostRules.validated_same other ok⟩),bill v go,
        by rw [next,clear noName,go,bind_ok]⟩
    intro m hit
    obtain ⟨p,get,stop⟩ := error m hit
    exact ⟨p,get,by rw [next,stop,bind_ok]⟩
  obtain ⟨err,stop,firstAt⟩ := host_refusal layout start ok (alloc.vec.Vec.deref a)
  exact .inl ⟨ok,err,by rw [enter,stop,bind_ok],firstAt⟩

theorem from_builder {s levels} (built : Built s levels)
    (fits : Registration.Fits s.arena s.access s.parents.val)
    (space : Space s.arena s.parents.val) (e : host.Entry) : HostRoute s e :=
  passage built.valid.1 fits (stored built) space e

end RustM4.Host.Storage
