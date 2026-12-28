import Proofs.M4.HeadForest
import Proofs.M4.Assoc
import Proofs.M4.Stack
import Relations.M4.Patterns

/-! State of one head inspection after a prefix of the written forest.
The two copies of a shared group are enough for every later one. -/

namespace RustM4.HeadRules

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {ps : List graph.Pattern} {levels : List (List graph.Pattern)}
  {done ys : List Item} {s : signature.shapes.Validity}

theorem collecting (p : graph.Pattern) : signature.shapes.collecting p = .ok (gathers p) := by
  cases h : p.kind with
  | Bind b => cases e : b.mode <;> simp [signature.shapes.collecting,h,e,gathers,capture,collects]
  | _ => simp [signature.shapes.collecting,h,gathers,capture]

def choose (first : Option graph.Name) (bs : List graph.Capture) : Option signature.Violation :=
  match first,bs with
  | some a,b::_ => some (.Multiple a b.name)
  | none,a::b::_ => some (.Multiple a.name b.name)
  | _,_ => none

theorem choose_cons (b : graph.Capture) (bs : List graph.Capture) :
    choose none (b::bs) = choose (some b.name) bs := by cases bs <;> rfl

theorem multiple_loop {it : Iter graph.Pattern} (rest : Rest it ps) (first : Option graph.Name) :
    signature.shapes.multiple_loop it first =
      .ok (choose first ((ps.filterMap capture).filter fun b => collects b.mode)) := by
  induction ps generalizing it first with
  | nil =>
    rw [signature.shapes.multiple_loop,exhausted rest,bind_ok]
    cases first <;> rfl
  | cons p ps ih =>
    obtain ⟨j,get,tail⟩ := more rest
    rw [signature.shapes.multiple_loop,get,bind_ok]
    cases h : p.kind with
    | Bind b =>
      cases e : b.mode with
      | Collecting =>
        have keep : collects b.mode = true := by simp [e,collects]
        cases first with
        | none => simp [h,collecting,gathers,capture,keep,ih tail,choose_cons]
        | some a => simp [h,collecting,gathers,capture,keep,choose]
      | _ => cases first <;> simp [h,e,collecting,gathers,capture,collects,ih tail]
    | _ => simp [h,capture,ih tail]

def crowd (levels : List (List graph.Pattern)) : Option signature.Violation :=
  (levels.findSome? pair).map fun x => .Multiple x.1 x.2

theorem multiple (v : Slice graph.Pattern) :
    signature.shapes.multiple v = .ok (crowd [v.val]) := by
  have start : Rest ⟨v,0⟩ v.val := by simp [Rest]
  simp only [signature.shapes.multiple,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
    multiple_loop start]
  congr 1
  simp only [crowd,pair,choose,List.findSome?_cons,List.findSome?_nil]
  rcases (v.val.filterMap capture).filter _ with _ | ⟨a,_ | ⟨b,_⟩⟩ <;> rfl

theorem crowd_append {a b : List (List graph.Pattern)} : crowd (a ++ b) = (crowd a).or (crowd b) := by
  simp only [crowd,List.findSome?_append]
  cases a.findSome? pair <;> rfl

theorem singleton (v : Slice graph.Pattern) :
    ∃ r, signature.shapes.singleton v = .ok r ∧ r.isSome = single v.val := by
  unfold signature.shapes.singleton
  rcases h : v.val with _ | ⟨q,_ | ⟨r,rest⟩⟩
  · have len : Slice.len v ≠ 1#usize := by
      intro eq
      have := congrArg UScalar.val eq
      simp [h] at this
    exact ⟨none,by simp [len],by simp [single]⟩
  · have len : Slice.len v = 1#usize := by
      apply eqval.mpr
      simp [h]
    cases c : gathers q with
    | true => exact ⟨none,by simp [len,fetch,h,collecting,c],by simp [single,c]⟩
    | false => exact ⟨some q,by simp [len,fetch,h,collecting,c],by simp [single,c]⟩
  · have len : Slice.len v ≠ 1#usize := by
      intro eq
      have := congrArg UScalar.val eq
      simp [h] at this
    exact ⟨none,by simp [len],by simp [single]⟩

structure Noted (levels : List (List graph.Pattern)) (done : List Item)
    (s : signature.shapes.Validity) : Prop where
  repeated : s.repeated = clash collects [] (captures done)
  multiple : s.multiple = crowd levels
  rule : s.result.rule = if done.any lone then some .Singleton else none
  singleton : s.result.singleton = (done.find? lone).bind (·.pattern.written)
  first : s.result.first = (done.find? bound).bind (·.pattern.written)
  binds : s.result.binds = done.any bound
  direct : s.result.direct = done.any fun x => x.outer && gathers x.pattern
  refers : s.result.«meta» = done.any fun x => (capture x.pattern).any fun b => refers b.mode
  misplaced : s.result.invalid_meta = misplaced done
  literal : s.result.literal = done.any fun x => literal x.pattern
  packed : s.result.unpack = done.any fun x => packed x.pattern

theorem doubled (twice : (ys ++ ys).Sublist done) :
    ∀ b ∈ captures ys, [b,b].Sublist (captures done) := by
  intro b mem
  have grow := twice.filterMap fun x => capture x.pattern
  rw [List.filterMap_append] at grow
  have one : [b].Sublist (captures ys) := List.singleton_sublist.mpr mem
  exact (one.append one).trans grow

theorem Noted.absorb (h : Noted levels done s) (twice : (ys ++ ys).Sublist done) :
    Noted levels (done ++ ys) s := by
  have inside : ∀ y ∈ ys, y ∈ done := fun y mem => twice.subset (List.mem_append_left _ mem)
  have any (f : Item → Bool) : (done ++ ys).any f = done.any f := by
    rw [List.any_append]
    cases e : done.any f with
    | true => rfl
    | false =>
      rw [List.any_eq_false] at e
      simpa [List.any_eq_false] using fun y mem => e y (inside y mem)
  have find (f : Item → Bool) : (done ++ ys).find? f = done.find? f := by
    rw [List.find?_append]
    cases e : done.find? f with
    | some _ => rfl
    | none =>
      rw [List.find?_eq_none] at e
      simpa [List.find?_eq_none] using fun y mem => e y (inside y mem)
  have quiet (test : graph.Mode → Bool) :
      clash test [] (captures (done ++ ys)) = clash test [] (captures done) := by
    rw [captures_append,clash_append]
    cases e : clash test [] (captures done) with
    | some _ => rfl
    | none => simpa using spent (doubled twice) e
  exact ⟨by rw [quiet,h.repeated],h.multiple,by rw [any,h.rule],by rw [find,h.singleton],
    by rw [find,h.first],by rw [any,h.binds],by rw [any,h.direct],by rw [any,h.refers],
    by rw [h.misplaced,HeadRules.misplaced,HeadRules.misplaced,any,quiet],
    by rw [any,h.literal],by rw [any,h.packed]⟩

structure Named (done : List Item) (width : Nat) (t : scope.Index graph.Mode)
    (zs : Assoc.Rows graph.Mode) : Prop where
  holds : Assoc.Holds t zs
  reads : ∀ n : graph.Name, Assoc.find zs n 0#usize = (earliest (captures done) n).map (·.mode)
  keys : ∀ z ∈ zs, z.1.2 = 0#usize ∧ z.1.1.val < width

theorem Named.absorb {t : scope.Index graph.Mode} {zs : Assoc.Rows graph.Mode} {w : Nat}
    (h : Named done w t zs) (twice : (ys ++ ys).Sublist done) : Named (done ++ ys) w t zs := by
  refine ⟨h.holds,fun n => ?_,h.keys⟩
  rw [h.reads,captures_append,earliest_append]
  cases e : earliest (captures done) n with
  | some _ => rfl
  | none =>
    have blank : earliest (captures ys) n = none := by
      simp only [earliest,List.find?_eq_none,decide_eq_true_eq] at e ⊢
      exact fun b mem => e b ((doubled twice b mem).subset (by simp))
    simp [blank]

end RustM4.HeadRules
