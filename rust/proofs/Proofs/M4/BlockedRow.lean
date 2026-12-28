import Proofs.M4.BlockedEdge
import Proofs.M4.UniqueDemand

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {p : Groups} {atKey : Home} {s : Reading} {sys : signature.System} {k : Key}
variable {i : Usize} {g : graph.Graph}

def pending : signature.rounds.Delay → Bool
  | .Clear => false
  | .Inherited | .Guard _ => true

set_option maxHeartbeats 1600000 in
theorem unknown_loop (index : Ownership.Aligned p.owners) (addr : Located p atKey) (lists : ExternalLists g sys)
    {e : signature.Equation} (read : sys.equations.val[k.val]? = some e)
    {j : Usize} {rs : List signature.Read} (tail : e.reads.val.drop j.val = rs) :
    ∃ wait, signature.rounds.Reading.unknown_loop s g sys p i k j = .ok wait ∧
      pending wait = rs.any (awaits g s atKey i) := by
  induction rs generalizing j with
  | nil =>
    have done : e.reads.val.length ≤ j.val := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [signature.rounds.Reading.unknown_loop,Roles.equation read,bind_ok]
    simp [fetch,List.getElem?_eq_none done,pending]
  | cons r rs ih =>
    obtain ⟨hit,next⟩ := Lifting.advance e.reads tail
    have required := relevant_read (s := s) index addr r.target
      (lists _ (List.mem_of_getElem? read) _ (List.mem_of_getElem? hit))
    obtain ⟨d,again,tag⟩ := ih next
    rw [signature.rounds.Reading.unknown_loop,Roles.equation read,bind_ok]
    simp only [fetch,show (alloc.vec.Vec.deref e.reads).val = e.reads.val from by simp,hit,
      bind_ok,lift,undecided,required,activated,again,List.any_cons,awaits,
      show (alloc.vec.Vec.deref s.classes).val = s.classes.val from by simp]
    cases guard : r.guard
    case' some guardKey =>
      cases b : (s.unassigned.val[guardKey.val]? == some true)
      case' true =>
        cases rel : relevant g s atKey r.target
        case true => simp [Option.any,b,pending]
      all_goals simp only [Option.any,b]
    all_goals
      cases active : enabled s.classes.val r
      case false => simp [tag]
      cases target : r.target
      case External => simp [tag]
      case Equation dest =>
        simp only [home index addr,waiting,bind_ok]
        cases w : (s.waiting.val[dest.val]? == some true) <;> cases a : atKey dest
        all_goals simp [pending]
        all_goals first | exact tag | split_ifs <;> simp_all [pending]

theorem unknown (index : Ownership.Aligned p.owners) (addr : Located p atKey) (lists : ExternalLists g sys)
    (bound : k.val < sys.equations.val.length) :
    ∃ wait, signature.rounds.Reading.unknown s g sys p i k = .ok wait ∧
      pending wait = delayed g s sys atKey i k := by
  simp [delayed,List.getElem?_eq_getElem bound,signature.rounds.Reading.unknown]
  exact unknown_loop index addr lists (List.getElem?_eq_getElem bound) (by simp)

theorem some_pending {ks : List Key} {it : core.slice.iter.Iter Key} (tail : Rest it ks)
    (index : Ownership.Aligned p.owners) (addr : Located p atKey) (lists : ExternalLists g sys) (bound : localKeys sys ks) :
    ∃ wait, signature.rounds.Reading.some_pending_loop it s g sys p i = .ok wait ∧
      pending wait = ks.any (delayed g s sys atKey i) := by
  induction ks generalizing it with
  | nil => rw [signature.rounds.Reading.some_pending_loop,exhausted tail,bind_ok];exact ⟨_,rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨j,step,next⟩ := more tail
    rw [signature.rounds.Reading.some_pending_loop,step,bind_ok]
    obtain ⟨d,read,tag⟩ := unknown (s := s) (i := i) index addr lists (bound k List.mem_cons_self)
    obtain ⟨t,cont,more⟩ := ih next (fun n mem => bound n (List.mem_cons_of_mem k mem))
    simp only [uncurry_apply_pair,read,bind_ok]
    cases d <;> simp_all [pending]

end RustM4.Support
