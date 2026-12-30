import Proofs.M4.ScopeAddresses

/-! Row splicing never duplicates an ordinary output. A holder
contributes all of its own rows at the splice position. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {i : graph.Instance} {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

def rowWidth (g : graph.Graph) (k : graph.Rows) :=
  ((g.rows.val[k.val]?).map (·.val.length)).getD 0

def fromHolder (g : graph.Graph) (m : graph.Member) : Nat :=
  match g.members.val[m.val]? with
  | none => 0
  | some prop =>
    match g.bodies.val[prop.body.val]? with
    | none => 0
    | some body =>
      if (beforeAssignment body).isSome then rowWidth g body.output else 0

def rowCount (g : graph.Graph) (a : graph.Algorithm) :=
  rowWidth g a.output + total (fromHolder g) a.properties.val

theorem containsRows.length {k xs} (source : containsRows g k xs) :
    xs.length = rowWidth g k := by
  obtain ⟨_,get,rfl⟩ := source
  simp [rowWidth,get]

theorem Consecutive.count {j xs rows} (seq : Consecutive i j xs rows) :
    rows.length = xs.length := by
  induction seq with
  | endAt => rfl
  | next _ ih => simp [ih]

theorem Woven.count {xs ms j k rows} (placed : Woven g i xs ms j k rows)
    (low : j ≤ xs.length) :
    k ≤ xs.length ∧ rows.length + j = k + total (fromHolder g) ms := by
  induction placed with
  | nil => exact ⟨low,by simp [total]⟩
  | @skip m v b tail _ _ _ prop body no _ ih =>
    obtain ⟨bound,cost⟩ := ih low
    have zero : fromHolder g m = 0 := by simp [fromHolder,prop,body,no]
    exact ⟨bound,by simpa [total,zero] using cost⟩
  | @holder m v b tail start stop rest pos part rhs prop body tag values seq _ ih =>
    have fee : fromHolder g m = rhs.length := by
      simp [fromHolder,prop,body,tag,values.length]
    have ordinary := seq.count
    rw [List.length_take,List.length_drop] at ordinary
    obtain ⟨bound,cost⟩ := ih (by omega)
    refine ⟨bound,?_⟩
    simp only [List.length_append,List.length_map,total,List.map_cons,List.sum_cons,fee] at cost ⊢
    omega

theorem Written.count {rows} (write : Written g i rows) (read : g.bodies.val[i.val]? = some a) :
    rows.length = rowCount g a := by
  obtain ⟨_,nodes,_,_,_,get,out,left,right,rfl⟩ := write
  cases Option.some.inj (get.symm.trans read)
  obtain ⟨low,cost⟩ := left.count (Nat.zero_le _)
  rw [rowCount,←out.length,List.length_append,right.count,List.length_drop]
  omega

theorem holder_sizes (links : Edges g) (seen : a ∈ g.bodies.val) :
    List.Forall₂ (HolderCost g) a.properties.val (a.properties.val.map (fromHolder g)) := by
  suffices ∀ ms : List graph.Member, ms ⊆ a.properties.val →
      List.Forall₂ (HolderCost g) ms (ms.map (fromHolder g)) from this _ (List.Subset.refl _)
  intro ms incl
  induction ms with
  | nil => exact .nil
  | cons m ms ih =>
    have prop := List.getElem?_eq_getElem (links.properties a seen _ (incl List.mem_cons_self))
    have body := List.getElem?_eq_getElem (links.members _ (List.mem_of_getElem? prop))
    refine .cons ⟨_,_,prop,body,?_⟩ (ih fun _ mem => incl (List.mem_cons_of_mem _ mem))
    have out := List.getElem?_eq_getElem (links.entries _ (List.mem_of_getElem? body)).2.1
    split
    · rename_i tag
      simp [fromHolder,prop,body,tag]
    rename_i tag
    exact ⟨_,⟨_,out,rfl⟩,by simp [fromHolder,prop,body,tag,rowWidth,out]⟩

end RustM4.Ownership
