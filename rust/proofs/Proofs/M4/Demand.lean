import Relations.M4.Demand
import Proofs.M4.Cardinality
import Proofs.M4.Index

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel RustM2

variable {s : signature.Selection} {g : graph.Graph} {n : graph.Node}

theorem final (s : signature.Selection) (k : signature.Key) :
    signature.Selection.answer s k = .ok (answer s k) := by
  simp [signature.Selection.answer,fetch,answer]
  cases s.answers.val[k.val]? <;> rfl

theorem role (s : signature.Selection) (r : signature.Role) :
    signature.Selection.value s r = .ok (enabled s r) := by
  cases r with
  | Guarded k =>
    rw [signature.Selection.value,final,bind_ok]
    cases hit : answer s k with
    | none => simp [enabled,opened,hit]
    | some a =>
      simp [enabled,opened,hit,bne_iff_ne,eqval]
      split <;> simp_all
  | _ => rfl

theorem callee {i : graph.Instance} (bound : i.val < s.system.signatures.val.length) :
    signature.seal.Selection.contract s i = .ok (contract s i) := by
  let sig := s.system.signatures.val[i.val]
  have read : s.system.signatures.val[i.val]? = some sig := List.getElem?_eq_getElem bound
  have access : signature.System.signature s.system i = .ok sig := by
    simp [signature.System.signature,fetch,read]
  rw [signature.seal.Selection.contract,access,bind_ok]
  simp only [contract,read,Option.bind_some]
  cases sig with
  | Known t =>
    cases t with
    | Equation k =>
      simp [final,head]
      cases answer s k <;> rfl
    | External => rfl
  | _ => rfl

theorem demand (safe : Bound s g n) :
    signature.seal.Selection.demand s g n = .ok (requested s g n) := by
  obtain ⟨u,stored,safe⟩ := safe
  have access : signature.System.usage s.system n = .ok u := by
    simp [signature.System.usage,fetch,stored]
  rw [signature.seal.Selection.demand,access,bind_ok,role,bind_ok]
  cases on : enabled s u.role with
  | false => simp [requested,stored,on,guard]
  | true =>
    cases get : u.callee with
    | none => simp [requested,stored,on,get,guard]
    | some c =>
      obtain ⟨valid,ps⟩ := safe c get on
      cases read : contract s c with
      | none => simp [requested,stored,on,get,guard,callee valid,read]
      | some p =>
        let list := g.patterns.val[p.val]'(ps _ read)
        have lookup : g.patterns.val[p.val]? = some list :=
          List.getElem?_eq_getElem (ps _ read)
        cases need : Cardinality.required list.val <;>
          simp [requested,stored,on,get,guard,callee valid,read,lookup,
            Cardinality.requires g p list lookup,need]

theorem active_role (s : signature.Selection) (r : signature.Read) :
    signature.Selection.value s
      (match r.guard with | none => .Value | some k => .Guarded k) = .ok (active s r) := by
  cases h : r.guard <;> simp [active,role,enabled,h]

theorem guarded {k : signature.Key} {a : signature.Answer} {v}
    (stored : s.answers.val[k.val]? = some (some a))
    (list : g.patterns.val[a.patterns.val]? = some v)
    (reserved : ∀ p : Vec graph.Pattern, g.patterns.val[a.patterns.val]? = some p →
      (p.val = [] ↔ a.patterns.val = 0)) :
    signature.Selection.value s (.Guarded k) = .ok (!v.val.isEmpty) := by
  rw [role]
  have zero := reserved v list
  cases empty : v.val <;> simp [enabled,opened,answer,stored,←zero,empty]

end RustM4.Lifting
