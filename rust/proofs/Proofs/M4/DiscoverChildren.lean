import Proofs.M4.DiscoverQueue
import Proofs.M4.FlagDirective

/-! Scheduling a clause preserves an enclosing waiting context.
A property can supply a holder only after the actual holder test.
Both routes schedule the destination body. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover RustM2 Ownership Configured.Absent

variable {g : graph.Graph} {s : Scan} {xs : List Job} {b : graph.Instance}
  {a : graph.Algorithm}

def armJob (u : graph.Arm) : Job := .body u.body

def propJob (g : graph.Graph) (m : graph.Member) : Job :=
  match g.members.val[m.val]? with
  | none => .body 0#usize
  | some p => .body p.body

theorem clauses (c : Context) (read : g.bodies.val[b.val]? = some a)
    (h : Holds s.work xs) (room : xs.length + a.arms.val.length ≤ Usize.max) :
    Scheduled s (a.arms.val.map armJob ++ xs) (Scan.clauses s g b c) := by
  rw [Scan.clauses,(Admit.body_iff ..).mpr read,bind_ok]
  let arms := a.arms
  suffices Scheduled s ((arms.val.take (alloc.vec.Vec.len arms).val).map armJob ++ xs)
      (Scan.clauses_loop s c arms (alloc.vec.Vec.len arms)) by simpa [arms] using this
  refine schedule arms.val armJob (fun t i => Scan.clauses_loop t c arms i)
    ?_ ?_ h _ (by simp) (by simpa using room)
  · intro t i eq
    rw [Scan.clauses_loop,ite_eq_right (by simp [UScalar.lt_equiv,eq])]
  intro t i k u prior eq get state free
  let j := core.num.Usize.saturating_sub i 1#usize
  have dec : j.val = k := by simp [j,RustM3.sub_val,eq]
  have push (d : Context) :
      ∃ (j' : Usize) (q : Work), j'.val = k ∧
        (do let p ← walk.Pending.push t.work (.Body u.body d)
            Scan.clauses_loop {t with work := p} c arms j) =
          Scan.clauses_loop {t with work := q} c arms j' ∧ Holds q (armJob u :: prior) := by
    obtain ⟨q,put,after⟩ := state.push (.Body u.body d) free
    exact ⟨j,q,dec,by rw [put,bind_ok],after⟩
  rw [Scan.clauses_loop,ite_eq_left (by simp [UScalar.lt_equiv,eq])]
  unfold j at dec
  simp only [lift,bind_ok,fetch,deref_val,dec,get,Context.with,Context.below]
  split <;> simp only [bind_ok,uncurry_apply_pair] <;> exact push _

theorem properties (links : Edges g) (safe : Readable g) (c : Context)
    (read : g.bodies.val[b.val]? = some a)
    (h : Holds s.work xs) (room : xs.length + a.properties.val.length ≤ Usize.max) :
    Scheduled s (a.properties.val.map (propJob g) ++ xs) (Scan.properties s g b c) := by
  rw [Scan.properties,(Admit.body_iff ..).mpr read,bind_ok]
  let ms := a.properties
  suffices Scheduled s ((ms.val.take (alloc.vec.Vec.len ms).val).map (propJob g) ++ xs)
      (Scan.properties_loop s g c ms (alloc.vec.Vec.len ms)) by simpa [ms] using this
  refine schedule ms.val (propJob g) (fun t i => Scan.properties_loop t g c ms i)
    ?_ ?_ h _ (by simp) (by simpa using room)
  · intro t i eq
    rw [Scan.properties_loop,ite_eq_right (by simp [UScalar.lt_equiv,eq])]
  intro t i k m prior eq get state free
  let j := core.num.Usize.saturating_sub i 1#usize
  have dec : j.val = k := by simp [j,RustM3.sub_val,eq]
  obtain ⟨p,member⟩ := element (safe.properties _ (List.mem_of_getElem? read) m
    (List.mem_of_getElem? get))
  obtain ⟨flag,test⟩ := FixedMiss.holding links safe t.directive member
  rw [Scan.properties_loop,ite_eq_left (by simp [UScalar.lt_equiv,eq])]
  let inside : Context := {c with
    allowed := true
    holder := if flag then some m else none
    level := core.num.Usize.saturating_add c.level 1#usize}
  obtain ⟨q,put,after⟩ := state.push (.Body p.body inside) free
  refine ⟨j,q,dec,?_,by simpa [propJob,member,job] using after⟩
  unfold j at dec ⊢
  cases flag <;> simp [lift,fetch,dec,get,Context.with,Context.below,test,
    (Admit.property_iff ..).mpr member,inside] at put ⊢ <;> rw [put,bind_ok]

end RustM4.SourceImage.Discovery
