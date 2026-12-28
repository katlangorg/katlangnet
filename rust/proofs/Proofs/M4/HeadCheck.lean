import Proofs.M4.HeadInspect
import Relations.M4.HostRules
import Proofs.M4.Priority

/-! The rules of one algorithm that is no alias. Each distinct head is
inspected once. A remembered report is the report of its head. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 HeadRules

abbrev Found := signature.shapes.Inspection
abbrev Heads := admission.invariants.Heads

/-- A head unfolds, and the table of its names has room. -/
def Headed (g : graph.Graph) (w : Nat) (q : graph.Patterns) : Prop :=
  ∃ v xs, g.patterns.val[q.val]? = some v ∧ Unfold g true v.val xs ∧
    ∀ b ∈ captures xs, b.name.val < w

structure Kept (g : graph.Graph) (h : Heads) (rows : Assoc.Rows Found) : Prop where
  table : Assoc.Holds h.seen rows
  right : ∀ r ∈ rows, r.1.2 = 0#usize ∧ ∃ v xs, g.patterns.val[r.1.1.val]? = some v ∧
    Unfold g true v.val xs ∧ Report v.val xs r.2

variable {g : graph.Graph} {w : Nat} {h : Heads} {rows : Assoc.Rows Found}
  {q : graph.Patterns} {i : graph.Instance} {n : Option graph.Name}
  {keep : graph.Instance → Bool} {p : Path}

theorem Kept.fresh (g : graph.Graph) :
    ∃ h, admission.invariants.Heads.new = .ok h ∧ Kept g h [] := by
  obtain ⟨t,make,ok⟩ := Assoc.fresh Found
  exact ⟨⟨t⟩,by simp only [admission.invariants.Heads.new,make,bind_ok],ok,by simp⟩

theorem Kept.count (k : Kept g h rows) : rows.length ≤ g.patterns.val.length := by
  refine k.table.limit (fun k => k.1.val) ?_ ?_
  · intro x mx y my eq
    have a := (k.right x mx).1
    have b := (k.right y my).1
    exact Prod.ext (eqval.mpr eq) (a.trans b.symm)
  · intro x mx
    obtain ⟨_,v,_,get,_⟩ := k.right x mx
    exact (List.getElem?_eq_some_iff.mp get).choose

theorem memo (fits : Fits g w) (k : Kept g h rows) (head : Headed g w q) :
    ∃ r h' rows', admission.invariants.Heads.inspect h g q = .ok (r,h') ∧ Kept g h' rows' ∧
      ∃ v xs, g.patterns.val[q.val]? = some v ∧ Unfold g true v.val xs ∧ Report v.val xs r := by
  rw [admission.invariants.Heads.inspect,k.table.get,bind_ok]
  cases hit : Assoc.find rows q 0#usize with
  | some r => exact ⟨r,h,rows,rfl,k,(k.right _ ((Assoc.member k.table.keys).mp hit)).2⟩
  | none =>
    obtain ⟨v,xs,get,unfold,small⟩ := head
    obtain ⟨r,run,report⟩ := inspect fits get unfold small
    have room : rows.length < Usize.max := lt_of_le_of_lt k.count (by have := fits.groups;omega)
    obtain ⟨t,put,table⟩ := k.table.put q 0#usize r room
    simp only [hit,Option.isNone_none,↓reduceIte] at table
    refine ⟨r,⟨t⟩,_,by simp only [run,bind_ok,put,uncurry_apply_pair],⟨table,?_⟩,v,xs,get,unfold,
      report⟩
    intro x mem
    rcases List.mem_append.mp mem with old|last
    · exact k.right x old
    · cases List.mem_singleton.mp last
      exact ⟨rfl,v,xs,get,unfold,report⟩

private theorem items {v : Vec graph.Pattern} (get : g.patterns.val[q.val]? = some v) :
    graph.Graph.items g q = .ok (alloc.vec.Vec.deref v) := by
  simp [graph.Graph.items,fetch,get]

private theorem bundle {r : graph.Rows} {v : Vec graph.Node}
    (get : g.rows.val[r.val]? = some v) :
    graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref v) := by
  simp [graph.Graph.bundle_items,fetch,get]

/-- The first violation of a head, by the rule that a report names. -/
theorem ruled {ps : List graph.Pattern} {xs : List Item} {r : Found} (rep : Report ps xs r) :
    (xs.any lone = true ∧ r.rule = some .Singleton) ∨
    (xs.any lone = false ∧ (crowded ps xs).isSome = true ∧ ∃ a b, r.rule = some (.Multiple a b)) ∨
    (xs.any lone = false ∧ (crowded ps xs).isSome = false ∧
      (clash collects [] (captures xs)).isSome = true ∧ ∃ n, r.rule = some (.Repeated n)) ∨
    (xs.any lone = false ∧ (crowded ps xs).isSome = false ∧
      (clash collects [] (captures xs)).isSome = false ∧ r.rule = none) := by
  have rule := rep.rule
  unfold violation at rule
  cases one : xs.any lone with
  | true => exact .inl ⟨rfl,by simpa [one] using rule⟩
  | false =>
    simp only [one,Bool.false_eq_true,↓reduceIte] at rule
    cases many : crowded ps xs with
    | some v =>
      refine .inr (.inl ⟨rfl,rfl,?_⟩)
      have shape := many
      simp only [crowded,Option.map_eq_some_iff] at shape
      obtain ⟨x,_,eq⟩ := shape
      exact ⟨x.1,x.2,by rw [rule,many,←eq];rfl⟩
    | none =>
      rw [many,Option.none_or] at rule
      cases twice : clash collects [] (captures xs) with
      | some n => exact .inr (.inr (.inl ⟨rfl,rfl,rfl,n,by rw [rule,twice];rfl⟩))
      | none => exact .inr (.inr (.inr ⟨rfl,rfl,rfl,by rw [rule,twice];rfl⟩))

/-- A written, inferred or clause head breaks the first rule that its
report shows. -/
theorem single_head (fits : Fits g w) (k : Kept g h rows) {a : graph.Algorithm} {b : Bool}
    (stored : body g i = some a) (kind : signed a.kind = some b)
    (head : Headed g w a.parameters) {out : Vec graph.Node}
    (row : g.rows.val[a.output.val]? = some out) :
    ∃ v h' rows', admission.invariants.Heads.check h g i n = .ok (v,h') ∧ Kept g h' rows' ∧
      Breaks g keep i p n v := by
  have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
  obtain ⟨r,h',rows',run,kept,v,xs,get,unfold,rep⟩ := memo fits k head
  refine ⟨ordinary b v.val xs out.val.length,h',rows',?_,kept,.ordinary stored kind get unfold row⟩
  have quiet : r.literal = xs.any fun x => literal x.pattern := rep.literal
  have meta' : r.invalid_meta = misplaced xs := rep.misplaced
  have lead : v.val.isEmpty = decide (v.val.length = 0) := by cases v.val <;> simp
  have tail : (out.val.length == 0) = decide (out.val.length = 0) := by
    cases out.val <;> simp
  have rules := ruled rep
  unfold ordinary
  cases shape : a.kind <;> simp only [shape,signed,Option.some.injEq,reduceCtorEq] at kind
  all_goals
    subst b
    rw [admission.invariants.Heads.check,read,bind_ok]
    simp only [shape,run,bind_ok,uncurry_apply_pair,items get,bundle row]
    rw [←quiet]
    cases r.literal with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      rcases rules with ⟨one,rule⟩|⟨one,many,_,_,rule⟩|⟨one,many,twice,_,rule⟩|⟨one,many,twice,rule⟩
      · simp [one,rule,admission.invariants.refused,refuse,rep.singleton]
      · simp [one,many,rule,admission.invariants.refused,refuse]
      · simp [one,many,twice,rule,admission.invariants.refused,refuse]
      · simp only [one,many,twice,rule,Bool.false_eq_true,↓reduceIte]
        rw [←meta']
        cases r.invalid_meta with
        | true => simp [admission.invariants.refused,refuse]
        | false =>
          rw [lead,tail]
          by_cases none' : v.val.length = 0
          · simp [none',core.slice.Slice.is_empty,Slice.length]
          · by_cases empty' : out.val.length = 0 <;>
              simp [none',empty',core.slice.Slice.is_empty,Slice.length,
                admission.invariants.refused,refuse,rep.first]

/-- One clause and its report. -/
def Told (g : graph.Graph) (arm : graph.Arm) (r : Found) : Prop :=
  ∃ v xs, g.patterns.val[arm.patterns.val]? = some v ∧ Unfold g true v.val xs ∧ Report v.val xs r

def isMultiple : Option signature.Violation → Bool
  | some (.Multiple _ _) => true
  | _ => false

def isRepeated : Option signature.Violation → Bool
  | some (.Repeated _) => true
  | _ => false

def alone (r : Found) : Option admission.Verdict :=
  match r.rule with
  | some .Singleton => some (refuse .SingletonSequence r.singleton)
  | _ => none

theorem family_loop (fits : Fits g w) {arms : List graph.Arm} {it : Iter graph.Arm}
    (rest : Rest it arms) (heads : ∀ a ∈ arms, Headed g w a.patterns) (k : Kept g h rows)
    (u m d r t : Bool) (s : Option admission.Verdict) :
    ∃ h' rows' rs, admission.invariants.Heads.family_loop it h g u s m d r t =
        .ok (h',u || rs.any (·.unpack),s.or (rs.findSome? alone),m || rs.any (isMultiple ·.rule),
          d || rs.any (·.direct),r || rs.any (isRepeated ·.rule),t || rs.any (·.«meta»)) ∧
      Kept g h' rows' ∧ List.Forall₂ (Told g) arms rs := by
  induction arms generalizing it h rows u m d r t s with
  | nil =>
    refine ⟨h,rows,[],?_,k,.nil⟩
    rw [admission.invariants.Heads.family_loop,exhausted rest]
    simp
  | cons a arms ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    obtain ⟨f,h₁,rows₁,run,kept,told⟩ := memo fits k (heads a List.mem_cons_self)
    obtain ⟨h₂,rows₂,rs,go,done,all⟩ := ih tail (fun x mem => heads x (List.mem_cons_of_mem _ mem)) kept
      (u || f.unpack) (m || isMultiple f.rule) (d || f.direct) (r || isRepeated f.rule)
      (t || f.«meta») (s.or (alone f))
    refine ⟨h₂,rows₂,f::rs,?_,done,.cons told all⟩
    rw [admission.invariants.Heads.family_loop,get,bind_ok,uncurry_apply_pair]
    simp only [run,bind_ok,uncurry_apply_pair]
    have goal : admission.invariants.Heads.family_loop j h₁ g (u || f.unpack) (s.or (alone f))
        (m || isMultiple f.rule) (d || f.direct) (r || isRepeated f.rule) (t || f.«meta») =
        .ok (h₂,u || (f::rs).any (·.unpack),s.or ((f::rs).findSome? alone),
          m || (f::rs).any (isMultiple ·.rule),d || (f::rs).any (·.direct),
          r || (f::rs).any (isRepeated ·.rule),t || (f::rs).any (·.«meta»)) := by
      rw [go]
      cases s <;> cases one : alone f <;>
        simp [List.any_cons,Bool.or_assoc,one]
    rw [←goal]
    cases rule : f.rule with
    | none =>
      cases u <;> cases d <;> cases t <;> cases s <;>
        simp [alone,rule,isMultiple,isRepeated]
    | some v =>
      cases v <;> cases u <;> cases d <;> cases t <;> cases s <;>
        simp [alone,rule,isMultiple,isRepeated,admission.invariants.refused,refuse,
          core.option.Option.is_none]

end RustM4.HostRules
