import Proofs.M4.HostChaseHop

/-! Termination of a funded chase is by the number of unused
places. A cycle consumes the additional closing edge, then the
validator stops. An acyclic chase retains its unused allowance. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Ownership ParentGraph Structural

variable {g : graph.Graph} {s : admission.order.Order} {keep : graph.Instance → Bool}
    {d : Network} {root : Part} {names : List graph.Name} {keys : List ContextKey}
    {places seen spare : List Place} {height steps work storage : Nat}
    {c u : Chains} {clock w : Meter} {path final : TrailVec} {out : Option graph.Node}
    {tab : scope.Index Unit}

def Restored (places : List Place) (height steps work storage : Nat)
    (u : Chains) (w : Meter) (final : TrailVec) (out : Option graph.Node) : Prop :=
  Room w work storage ∧ (out = none →
    Aligned u.known ∧ u.known.entries.val.length + final.val.length ≤ Usize.max ∧
    ∃ ys rest, Pairs u.slots.val final.val ys ∧ LeftToVisit u places ys rest ∧
      Reserve w height steps work storage rest.length)

theorem unchanged (pairs : Pairs c.slots.val path.val seen)
    (aligned : Aligned c.known)
    (space : c.known.entries.val.length + path.val.length ≤ clock.storage.val)
    (pending : LeftToVisit c places seen spare)
    (room : Reserve clock height steps work storage spare.length) :
    Restored places height steps work storage c clock path none :=
  ⟨room.intact,fun _ => ⟨aligned,space.trans (storage_bound clock),_,_,pairs,pending,room⟩⟩

private theorem close {stop : Option graph.Node} :
    admission.aliases.Chains.chase_loop0 none c g s clock tab path stop =
      .ok (c,clock,path,stop) := by
  rw [admission.aliases.Chains.chase_loop0.eq_def]

theorem chase_trace (cover : Covers g d root keep names keys places height steps)
    (field : Field g s keep (Occurs g keep root)) (context : Contexts c)
    {x l} (lands : Lands g (Occurs g keep root) c.slots.val x l)
    (uses : Includes places g x) (trail : Trail g keep seen x)
    (index : Index c path tab seen) (aligned : Aligned c.known)
    (capacity : c.slots.val.length ≤ clock.storage.val)
    (space : c.known.entries.val.length + path.val.length ≤ clock.storage.val)
    (pending : LeftToVisit c places seen spare)
    (room : Reserve clock height steps work storage spare.length)
    (call : admission.aliases.Chains.chase_loop0 l c g s clock tab path none =
      .ok (u,w,final,out)) :
    Restored places height steps work storage u w final out := by
  generalize eq : spare.length = n
  induction n using Nat.strong_induction_on generalizing c x l seen tab path clock spare with
  | ind n ih =>
    have done := unchanged index.pairs aligned space pending room
    cases lands with
    | none =>
      rw [close] at call
      cases Result.ok_injective call
      exact done
    | @some i p k code at' =>
      obtain ⟨a,stored⟩ := field.stored at'
      have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
      rw [admission.aliases.Chains.chase_loop0.eq_def] at call
      simp only [read,bind_ok] at call
      cases kind : a.kind
      case Alias node _ _ =>
        have tar : target g i = some node := by simp [target,stored,kind]
        have member := uses _ rfl (by simp [tar])
        obtain ⟨o,look,_⟩ := indexed aligned i k
        simp only [kind,look,bind_ok] at call
        cases o
        case some =>
          simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,
            ↓reduceIte,close] at call
          cases Result.ok_injective call
          exact done
        obtain ⟨_,_,_,m,scale,reserve,charge,paid,rise⟩ :=
          first_charge clock height steps work storage spare.length room
        have low : path.val.length < Usize.max := by have := storage_bound m; omega
        obtain ⟨fresh,tab',put,_,novel,_⟩ := insert index.good i k () (by rw [index.size];exact low)
        have met := index.contains (i := i) context code
        simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte,scale,
          reserve,charge,put,bind_ok,uncurry_apply_pair] at call
        cases fresh with
        | false =>
          have prior : (⟨i,outside g i p⟩ : Place) ∈ seen := by
            by_contra absent
            exact Bool.false_ne_true (novel.mpr (mt met.mp absent))
          obtain ⟨_,blame,_⟩ := followed index.pairs trail prior
          simp only [Bool.false_eq_true,↓reduceIte,blame,bind_ok,close] at call
          cases Result.ok_injective call
          exact ⟨room.finish paid,by simp⟩
        | true =>
          obtain ⟨path',push,len⟩ := RustM2.push path ⟨k,i⟩ low
          have fresh := mt met.mpr (novel.mp rfl)
          have missed := unseen context aligned code look rfl
          obtain ⟨rest,size,left⟩ := pending.take member missed fresh (.refl c)
          rw [size] at room
          obtain ⟨_,_,_,_,b,t,y,add,move,ok,grow,cap,adv,after,den,atNext,next⟩ :=
            hop cover field context at' code capacity tar member room paid rise
          simp only [↓reduceIte,push,add,move,bind_ok,uncurry_apply_pair] at call
          have left' : LeftToVisit b places (⟨i,outside g i p⟩::seen) rest := by
            intro z mem
            exact (left z mem).imp_left fun a => a.grow grow
          have available : b.known.entries.val.length + path'.val.length ≤ t.storage.val := by
            rw [grow.known,len,List.length_append,List.length_singleton]
            omega
          exact ih rest.length (by omega) ok atNext next (.cons tar den trail)
            (index.push code low put push grow) (by rw [grow.known];exact aligned)
            cap available left' after call rfl
      all_goals
        simp only [kind,close] at call
        cases Result.ok_injective call
        exact done

end RustM4.HostRules.Allowance
