import Relations.M4.Physical
import Proofs.M4.Transport

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {i : graph.Instance}

private theorem parent_read {b : scope.Level} (read : s.levels.val[i.val]? = some b) :
    exposure.levels.parent s i = .ok (lexicalParent s b) := by
  have lookup : scope.Scopes.level s i = .ok b := by simp [scope.Scopes.level,fetch,read]
  rw [exposure.levels.parent,lookup,bind_ok]
  cases hit : b.ingress with
  | none => simp [lexicalParent,hit]
  | some r =>
    cases r with
    | Block n =>
      simp [scope.Scopes.site,fetch,lexicalParent,hit]
      cases s.sites.val[n.val]? with
      | none => simp
      | some o => cases o <;> simp
    | _ => simp [lexicalParent,hit]

def lines (g : graph.Graph) (s : scope.Scopes) (it : Cursor graph.Algorithm) (ls : Vec Level) :=
  exposure.levels.Levels.new_loop0 it g.levels g.next_identity g.names g.nodes g.rows
    g.links g.patterns g.bodies g.members s ls

private theorem next {a : graph.Algorithm} {b : scope.Level} {ls v : Vec Level}
    {it after : Cursor graph.Algorithm}
    (get : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter graph.Algorithm) it =
        .ok (some (it.count,a),after))
    (addr : g.bodies.val[it.count.val]? = some a)
    (read : s.levels.val[it.count.val]? = some b)
    (push : alloc.vec.Vec.push ls (placed s a b) = .ok v) :
    lines g s it ls = lines g s after v := by
  have lookup : scope.Scopes.level s it.count = .ok b := by simp [scope.Scopes.level,fetch,read]
  rw [lines,exposure.levels.Levels.new_loop0,get,bind_ok]
  have graphRead := Transport.body addr
  generalize he : a.module.isSome = external at *
  have eq : (if external then Result.ok b.parent else exposure.levels.parent s it.count) =
      Result.ok (if a.module.isSome then b.parent else lexicalParent s b) := by
    cases external <;> simp [he,parent_read read]
  have pushAt : alloc.vec.Vec.push ls (⟨if a.module.isSome then b.parent else lexicalParent s b,
      match b.ingress with | some (.Arm _ _) => true | _ => false⟩ : Level) = .ok v := push
  simp [lookup,graphRead]
  cases hit : b.ingress with
  | none =>
    simp [hit,he] at pushAt
    simp [he,eq,pushAt,lines]
  | some x =>
    cases x <;> simp [hit,he] at pushAt <;> simp [he,eq,pushAt,lines]

theorem placements {it : Cursor graph.Algorithm} {ls : Vec Level}
    {algorithms : List graph.Algorithm} {levels : List scope.Level}
    (tail : Rest it.iter algorithms) (length : ls.val.length = it.count.val)
    (alg : g.bodies.val.drop it.count.val = algorithms)
    (lev : s.levels.val.drop it.count.val = levels)
    (all : algorithms.length ≤ levels.length)
    (room : it.count.val + algorithms.length ≤ Usize.max) :
    ∃ v, lines g s it ls = .ok v ∧ v.val = ls.val ++ List.zipWith (placed s) algorithms levels := by
  induction algorithms generalizing it ls levels with
  | nil => exact ⟨ls,by rw [lines,exposure.levels.Levels.new_loop0,last tail];simp,by simp⟩
  | cons a rest ih =>
    cases levels with
    | nil => simp at all
    | cons b bs =>
      obtain ⟨j,get,more,inc⟩ := advance tail room
      have addr : g.bodies.val[it.count.val]? = some a := by
        simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0:Nat)]?) alg
      have read : s.levels.val[it.count.val]? = some b := by
        simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0:Nat)]?) lev
      simp only [List.length_cons] at room all
      obtain ⟨v,push,eq⟩ := RustM2.push ls (placed s a b) (by omega)
      have ag : g.bodies.val.drop j.count.val = rest := by
        rw [inc,←List.drop_drop,alg];rfl
      have lg : s.levels.val.drop j.count.val = bs := by
        rw [inc,←List.drop_drop,lev];rfl
      obtain ⟨out,run,size⟩ := ih (ls := v) more (by simp [inc,eq,length]) ag lg (by omega) (by omega)
      exact ⟨out,(next get addr read push).trans run,by simp [size,eq]⟩

/-- Each iteration must read its matching scope before it can append
the level. A missing scope prevents even a partial result. -/
theorem placements_complete {it : Cursor graph.Algorithm} {ls v : Vec Level}
    {algorithms : List graph.Algorithm} {levels : List scope.Level}
    (tail : Rest it.iter algorithms) (length : ls.val.length = it.count.val)
    (alg : g.bodies.val.drop it.count.val = algorithms)
    (lev : s.levels.val.drop it.count.val = levels)
    (room : it.count.val + algorithms.length ≤ Usize.max)
    (call : lines g s it ls = .ok v) : algorithms.length ≤ levels.length := by
  induction algorithms generalizing it ls levels with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨j,get,more,inc⟩ := advance tail room
    have readAt := congrArg (fun xs => xs[(0:Nat)]?) lev
    simp only [List.getElem?_drop,Nat.add_zero] at readAt
    cases levels with
    | nil =>
      rw [lines,exposure.levels.Levels.new_loop0,get,bind_ok] at call
      simp [scope.Scopes.level,fetch,readAt] at call
    | cons b bs =>
      have addr : g.bodies.val[it.count.val]? = some a := by
        simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0:Nat)]?) alg
      have read : s.levels.val[it.count.val]? = some b := readAt
      simp only [List.length_cons] at room
      obtain ⟨out,push,eq⟩ := RustM2.push ls (placed s a b) (by omega)
      have ag : g.bodies.val.drop j.count.val = rest := by
        rw [inc,←List.drop_drop,alg];rfl
      have lg : s.levels.val.drop j.count.val = bs := by
        rw [inc,←List.drop_drop,lev];rfl
      rw [next get addr read push] at call
      exact Nat.succ_le_succ (ih more (by simp [inc,eq,length]) ag lg (by omega) call)

end RustM4.Access
