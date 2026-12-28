import Proofs.M4.HeadState

/-! One written pattern changes the inspection state as the rules
describe. Opening a group is separate from reading its own form. -/

namespace RustM4.HeadRules

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {levels more : List (List graph.Pattern)} {done : List Item}
  {s t : signature.shapes.Validity} {p : graph.Pattern} {o : Bool} {inner : List graph.Pattern}
  {names : Assoc.Rows graph.Mode} {w : Nat}

theorem Named.few {t : scope.Index graph.Mode} (h : Named done w t names) : names.length ≤ w := by
  refine h.holds.limit (fun k => k.1.val) ?_ (fun x mem => (h.keys x mem).2)
  intro x mx y my eq
  exact Prod.ext (eqval.mpr eq) ((h.keys x mx).1.trans (h.keys y my).1.symm)

private theorem lookup (h : Named done w s.names names) (b : graph.Capture) :
    scope.Index.get s.names b.name 0#usize = .ok ((earliest (captures done) b.name).map (·.mode)) := by
  rw [h.holds.get,h.reads]

def after (s : signature.shapes.Validity) (done : List Item) (p : graph.Pattern)
    (b : graph.Capture) (o : Bool) : signature.shapes.Inspection :=
  { s.result with
    binds := true
    first := if s.result.binds then s.result.first else p.written
    direct := s.result.direct || (o && collects b.mode)
    «meta» := s.result.«meta» || refers b.mode
    invalid_meta := s.result.invalid_meta || (!o && refers b.mode) || fires refers (captures done) b }

theorem bind_run (h : Named done w s.names names) (room : w < Usize.max)
    (b : graph.Capture) (kind : p.kind = .Bind b) (o : Bool) (small : b.name.val < w) :
    ∃ t us, signature.shapes.Validity.bind s p b o = .ok t ∧ t.groups = s.groups ∧
      t.pending = s.pending ∧ t.multiple = s.multiple ∧ t.result = after s done p b o ∧
      t.repeated = s.repeated.or
        (if fires collects (captures done) b then some b.name else none) ∧
      Named (done ++ [⟨o,p,[]⟩]) w t.names us := by
  have read := lookup h b
  have own : captures [(⟨o,p,[]⟩ : Item)] = [b] := by simp [captures,capture,kind]
  have gather : gathers p = collects b.mode := by simp [gathers,capture,kind]
  cases e : earliest (captures done) b.name with
  | some a =>
    rw [e] at read
    have still : Named (done ++ [⟨o,p,[]⟩]) w s.names names := by
      refine ⟨h.holds,fun n => ?_,h.keys⟩
      rw [h.reads,captures_append,own,earliest_append]
      by_cases eq : b.name = n
      · subst n
        simp [e]
      · simp [earliest,eq]
    have run : ∃ t, signature.shapes.Validity.bind s p b o = .ok t ∧ t.names = s.names ∧
        t.groups = s.groups ∧ t.pending = s.pending ∧ t.multiple = s.multiple ∧
        t.result = after s done p b o ∧ t.repeated = s.repeated.or
          (if fires collects (captures done) b then some b.name else none) := by
      unfold signature.shapes.Validity.bind
      simp only [read,after,fires,e,Option.map_some,Option.any_some]
      cases m : b.mode <;> cases k : a.mode <;> cases o <;> cases bs : s.result.binds <;>
        cases r : s.repeated <;> simp [collects,refers,collecting,gather,m]
    obtain ⟨t,run,sameNames,groups,pending,multiple,result,again⟩ := run
    exact ⟨t,names,run,groups,pending,multiple,result,again,by rw [sameNames];exact still⟩
  | none =>
    rw [e] at read
    have fresh : Assoc.find names b.name 0#usize = none := by rw [h.reads,e];rfl
    obtain ⟨u,put,holds⟩ := h.holds.put b.name 0#usize b.mode (Nat.lt_of_le_of_lt h.few room)
    simp only [fresh,Option.isNone_none,↓reduceIte] at put holds
    have next : Named (done ++ [⟨o,p,[]⟩]) w u (names ++ [((b.name,0#usize),b.mode)]) := by
      refine ⟨holds,fun n => ?_,?_⟩
      · rw [Assoc.find_append,h.reads,captures_append,own,earliest_append,Assoc.find_one]
        cases k : earliest (captures done) n with
        | some a => rfl
        | none => by_cases eq : b.name = n <;> simp [earliest,eq]
      · intro z mem
        rcases List.mem_append.mp mem with mem | mem
        · exact h.keys z mem
        · rw [List.mem_singleton] at mem
          subst z
          exact ⟨rfl,small⟩
    have run : ∃ t, signature.shapes.Validity.bind s p b o = .ok t ∧ t.names = u ∧
        t.groups = s.groups ∧ t.pending = s.pending ∧ t.multiple = s.multiple ∧
        t.result = after s done p b o ∧ t.repeated = s.repeated.or
          (if fires collects (captures done) b then some b.name else none) := by
      unfold signature.shapes.Validity.bind
      simp only [read,after,fires,e,Option.map_none,Option.any_none]
      cases m : b.mode <;> rw [m] at put <;> cases o <;> cases bs : s.result.binds <;>
        simp [collects,refers,collecting,gather,m,put]
    obtain ⟨t,run,sameNames,groups,pending,multiple,result,again⟩ := run
    exact ⟨t,_,run,groups,pending,multiple,result,again,by rw [sameNames];exact next⟩

private theorem found (f : Item → Bool) : (done.find? f).isSome = done.any f := by
  rw [Bool.eq_iff_iff]
  simp [List.find?_isSome]

theorem Noted.bind (h : Noted levels done s) (b : graph.Capture) (kind : p.kind = .Bind b)
    (multiple : t.multiple = s.multiple) (result : t.result = after s done p b o)
    (again : t.repeated = s.repeated.or
      (if fires collects (captures done) b then some b.name else none)) :
    Noted levels (done ++ [⟨o,p,[]⟩]) t := by
  have own : captures [(⟨o,p,[]⟩ : Item)] = [b] := by simp [captures,capture,kind]
  have gather : gathers p = collects b.mode := by simp [gathers,capture,kind]
  have last (test : graph.Mode → Bool) (prior : List graph.Capture) :
      clash test prior [b] = if fires test prior b then some b.name else none := rfl
  have plain : lone ⟨o,p,[]⟩ = false := by simp [lone,sequence,kind]
  have binding : bound ⟨o,p,[]⟩ = true := by simp [bound,capture,kind]
  constructor
  · rw [again,h.repeated,captures_append,own,clash_append,List.nil_append,last]
  · rw [multiple,h.multiple]
  · rw [result]
    simp [after,h.rule,plain]
  · rw [result]
    simp [after,h.singleton,List.find?_append,plain]
  · rw [result]
    have link := found (done := done) bound
    simp only [after,h.first,h.binds,List.find?_append]
    cases e : done.find? bound with
    | none =>
      rw [e] at link
      simp [← link,binding]
    | some a =>
      rw [e] at link
      simp [← link]
  · rw [result]
    simp [after,binding]
  · rw [result]
    simp [after,h.direct,gather]
  · rw [result]
    simp [after,h.refers,capture,kind]
  · rw [result]
    simp only [after,h.misplaced,HeadRules.misplaced,captures_append,own,clash_append,
      List.nil_append,last,List.any_append,List.any_cons,List.any_nil,Bool.or_false,
      Option.isSome_or,capture,kind,Option.any_some]
    cases fires HeadRules.refers (captures done) b <;>
      cases (clash HeadRules.refers [] (captures done)).isSome <;>
      cases !o && HeadRules.refers b.mode <;> simp
  · rw [result]
    simp [after,h.literal,HeadRules.literal,kind]
  · rw [result]
    simp [after,h.packed,HeadRules.packed,kind]

/-- The effect of a pattern that is not a capture, before its group opens. -/
def marked (s : signature.shapes.Validity) (p : graph.Pattern) (inner : List graph.Pattern) :
    signature.shapes.Inspection :=
  let hit := s.result.rule.isNone && (sequence p && single inner)
  { s.result with
    rule := if hit then some .Singleton else s.result.rule
    singleton := if hit then p.written else s.result.singleton
    literal := s.result.literal || literal p
    unpack := s.result.unpack || packed p }

theorem Noted.mark (h : Noted levels done s) (free : capture p = none)
    (again : t.repeated = s.repeated) (multiple : t.multiple = crowd more)
    (result : t.result = marked s p inner) : Noted more (done ++ [⟨o,p,inner⟩]) t := by
  have own : captures [(⟨o,p,inner⟩ : Item)] = [] := by simp [captures,free]
  have gather : gathers p = false := by simp [gathers,free]
  have loose : bound ⟨o,p,inner⟩ = false := by simp [bound,free]
  have link := found (done := done) lone
  constructor
  · rw [again,h.repeated,captures_append,own,List.append_nil]
  · exact multiple
  · rw [result]
    simp only [marked,h.rule,List.any_append,List.any_cons,List.any_nil,Bool.or_false,lone]
    cases done.any lone <;> cases sequence p && single inner <;> simp
  · rw [result]
    simp only [marked,h.rule,h.singleton,List.find?_append]
    cases e : done.find? lone with
    | some a =>
      rw [e] at link
      simp [← link]
    | none =>
      rw [e] at link
      cases k : sequence p && single inner <;> simp [← link,lone,k]
  · rw [result]
    simp [marked,h.first,List.find?_append,loose]
  · rw [result]
    simp [marked,h.binds,loose]
  · rw [result]
    simp [marked,h.direct,gather]
  · rw [result]
    simp [marked,h.refers,free]
  · rw [result]
    simp [marked,h.misplaced,HeadRules.misplaced,captures_append,own,free]
  · rw [result]
    simp [marked,h.literal]
  · rw [result]
    simp [marked,h.packed]

private theorem items {id : graph.Patterns} {v : Vec graph.Pattern}
    (read : g.patterns.val[id.val]? = some v) :
    graph.Graph.items g id = .ok (alloc.vec.Vec.deref v) := by
  have d : (alloc.vec.Vec.deref g.patterns).val = g.patterns.val := Slice.from_val _ _
  simp [graph.Graph.items,fetch,d,read]

/-- A group opens on its first and on its second use only. -/
theorem enter {c : graph.Patterns} {v : Vec graph.Pattern} (read : g.patterns.val[c.val]? = some v)
    {stack : List (graph.Patterns × Usize)} (work : Stack s.pending stack)
    (room : stack.length < Usize.max) {zs : Assoc.Rows Unit} (holds : Assoc.Holds s.groups zs)
    (few : zs.length < Usize.max) :
    ∃ t us, signature.shapes.Validity.enter s g c = .ok t ∧ Assoc.Holds t.groups us ∧
      t.names = s.names ∧ t.repeated = s.repeated ∧ t.result = s.result ∧
      ((Assoc.find zs c 0#usize ≠ none ∧ Assoc.find zs c 1#usize ≠ none ∧ us = zs ∧
          t.multiple = s.multiple ∧ Stack t.pending stack) ∨
        ∃ k, (k = 0#usize ∨ k = 1#usize ∧ Assoc.find zs c 0#usize ≠ none) ∧
          Assoc.find zs c k = none ∧ us = zs ++ [((c,k),())] ∧
          t.multiple = s.multiple.or (crowd [v.val]) ∧ Stack t.pending ((c,0#usize)::stack)) := by
  have inside : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  have pairing := multiple (alloc.vec.Vec.deref v)
  rw [inside] at pairing
  obtain ⟨a,first,ha⟩ := holds.put c 0#usize () few
  obtain ⟨next,put,stacked⟩ := work.push (c,0#usize) room
  cases e : Assoc.find zs c 0#usize with
  | none =>
    simp only [e,Option.isNone_none,↓reduceIte] at first ha
    refine ⟨{s with groups := a, multiple := s.multiple.or (crowd [v.val]), pending := next},_,
      ?_,ha,rfl,rfl,rfl,.inr ⟨0#usize,.inl rfl,e,rfl,rfl,stacked⟩⟩
    simp only [signature.shapes.Validity.enter,first,bind_ok]
    cases m : s.multiple <;> simp [items read,pairing,put]
  | some _ =>
    simp only [e,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at first ha
    obtain ⟨b,second,hb⟩ := ha.put c 1#usize () few
    cases f : Assoc.find zs c 1#usize with
    | none =>
      simp only [f,Option.isNone_none,↓reduceIte] at second hb
      refine ⟨{s with groups := b, multiple := s.multiple.or (crowd [v.val]), pending := next},_,
        ?_,hb,rfl,rfl,rfl,.inr ⟨1#usize,.inr ⟨rfl,by simp⟩,f,rfl,rfl,stacked⟩⟩
      simp only [signature.shapes.Validity.enter,first,bind_ok]
      cases m : s.multiple <;> simp [items read,pairing,put,second]
    | some _ =>
      simp only [f,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at second hb
      refine ⟨{s with groups := b},_,?_,hb,rfl,rfl,rfl,
        .inl ⟨by simp,by simp,rfl,rfl,work⟩⟩
      simp [signature.shapes.Validity.enter,first,second]

end RustM4.HeadRules
