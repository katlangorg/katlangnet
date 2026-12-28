import Relations.M4.HeadRules

/-! Facts about a written forest and its repeated names. A copy of a
group whose captures were already written twice changes no verdict. -/

namespace RustM4.HeadRules

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {o : Bool} {ps : List graph.Pattern} {xs ys : List Item}

theorem same {a : Option graph.Patterns} {v w : List graph.Pattern}
    (h : Patterns.Contents g a v) (k : Patterns.Contents g a w) : v = w := by
  cases a with
  | none => exact Eq.trans h (Eq.symm k)
  | some id =>
    obtain ⟨x,read,eq⟩ := h
    obtain ⟨y,again,eq'⟩ := k
    rw [read] at again
    cases again
    exact eq.symm.trans eq'

theorem unique (h : Unfold g o ps xs) (k : Unfold g o ps ys) : xs = ys := by
  induction h generalizing ys with
  | nil => cases k;rfl
  | cons here _ _ ih jh =>
    cases k with
    | cons there below rest =>
      cases same here there
      cases ih below
      cases jh rest
      rfl

/-- A group inside a forest has a strictly shorter unfolding. -/
theorem shorter (h : Unfold g o ps xs) : ∀ x ∈ xs, ∀ c, Patterns.child x.pattern = some c →
    ∃ ys, Patterns.Contents g (some c) x.level ∧ Unfold g false x.level ys ∧
      ys.length < xs.length := by
  induction h with
  | nil => simp
  | @cons o p ps inner below rest here _ _ ih jh =>
    intro x mem c down
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with eq | mem | mem
    · subst x
      simp only at down
      rw [down] at here
      exact ⟨below,here,‹_›,by simp⟩
    · obtain ⟨ys,read,unfold,lt⟩ := ih x mem c down
      exact ⟨ys,read,unfold,by simp;omega⟩
    · obtain ⟨ys,read,unfold,lt⟩ := jh x mem c down
      exact ⟨ys,read,unfold,by simp;omega⟩

/-- No group occurs inside its own unfolding. -/
theorem apart {c : graph.Patterns} (read : Patterns.Contents g (some c) ps)
    (h : Unfold g false ps xs) : ∀ x ∈ xs, Patterns.child x.pattern ≠ some c := by
  intro x mem down
  obtain ⟨ys,again,unfold,lt⟩ := shorter h x mem c down
  rw [← same read again] at unfold
  rw [unique unfold h] at lt
  exact Nat.lt_irrefl _ lt

section

variable {test : graph.Mode → Bool} {prior bs cs : List graph.Capture} {b : graph.Capture}

theorem captures_append : captures (xs ++ ys) = captures xs ++ captures ys := by
  simp [captures]

theorem earliest_append {n : graph.Name} :
    earliest (bs ++ cs) n = (earliest bs n).or (earliest cs n) := by
  simp [earliest,List.find?_append]

theorem clash_append :
    clash test prior (bs ++ cs) = (clash test prior bs).or (clash test (prior ++ bs) cs) := by
  induction bs generalizing prior with
  | nil => simp [clash]
  | cons b bs ih =>
    simp only [List.cons_append,clash]
    split
    · simp
    · rw [ih]
      simp

theorem written (mem : b ∈ prior) : ∃ a, earliest prior b.name = some a := by
  apply Option.isSome_iff_exists.mp
  simp only [earliest,List.find?_isSome]
  exact ⟨b,mem,by simp⟩

theorem silent (twice : ∀ b ∈ cs, [b,b].Sublist bs) (none : clash test [] bs = Option.none) :
    ∀ b ∈ cs, ∀ more, fires test (bs ++ more) b = false := by
  intro b mem more
  obtain ⟨x,y,split,inside,rest⟩ := List.cons_sublist_iff.mp (twice b mem)
  obtain ⟨s,t,eq⟩ := List.append_of_mem (List.singleton_sublist.mp rest)
  obtain ⟨a,get⟩ := written (prior := x ++ s) (List.mem_append_left s inside)
  have form : bs = (x ++ s) ++ b::t := by simp [split,eq]
  have quiet : fires test (x ++ s) b = false := by
    rw [form,clash_append,Option.or_eq_none_iff] at none
    have := none.2
    simp only [List.nil_append,clash] at this
    by_contra on
    rw [Bool.not_eq_false] at on
    simp [on] at this
  simp only [fires,form,earliest_append,get] at quiet ⊢
  simpa using quiet

/-- A further copy of captures that were written twice is never first. -/
theorem spent (twice : ∀ b ∈ cs, [b,b].Sublist bs) (none : clash test [] bs = Option.none) :
    clash test bs cs = Option.none := by
  have quiet := silent twice none
  have each (more : List graph.Capture) : clash test (bs ++ more) cs = Option.none := by
    clear twice
    induction cs generalizing more with
    | nil => rfl
    | cons c cs ih =>
      simp only [clash,quiet c (by simp) more,Bool.false_eq_true,↓reduceIte]
      rw [List.append_assoc]
      exact ih (fun b mem => quiet b (List.mem_cons_of_mem _ mem)) _
  simpa using each []

/-- A first clash exists exactly if a name repeats and one of its
captures satisfies the test. -/
theorem repeats : (clash test [] bs).isSome ↔ Repeats test bs := by
  have grow : ∀ (cs prior : List graph.Capture),
      (clash test prior cs).isSome ↔ ∃ x b y, cs = x ++ b::y ∧ fires test (prior ++ x) b = true := by
    intro cs
    induction cs with
    | nil => intro prior;simp [clash]
    | cons c cs ih =>
      intro prior
      simp only [clash]
      split
      next on => simp only [Option.isSome_some,true_iff]; exact ⟨[],c,cs,rfl,by simpa using on⟩
      next off =>
        rw [ih]
        constructor
        · rintro ⟨x,b,y,eq,on⟩
          exact ⟨c::x,b,y,by simp [eq],by simpa using on⟩
        · rintro ⟨x,b,y,eq,on⟩
          cases x with
          | nil =>
            simp only [List.nil_append,List.cons.injEq] at eq
            cases eq.1
            exact (off (by simpa using on)).elim
          | cons z x =>
            simp only [List.cons_append,List.cons.injEq] at eq
            cases eq.1
            exact ⟨x,b,y,eq.2,by simpa using on⟩
  rw [grow]
  simp only [List.nil_append]
  constructor
  · rintro ⟨x,b,y,eq,on⟩
    cases get : earliest x b.name with
    | none => simp [fires,get] at on
    | some a =>
      have inside := List.mem_of_find?_eq_some get
      have named : a.name = b.name := by simpa using List.find?_some get
      simp only [fires,get,Option.any_some,Bool.or_eq_true] at on
      refine ⟨b.name,?_,?_⟩
      · obtain ⟨s,t,split⟩ := List.append_of_mem inside
        simp only [eq,split,List.filter_append,List.filter_cons,named,decide_true,
          ↓reduceIte,List.length_append,List.length_cons]
        omega
      · rcases on with on | on
        · exact ⟨a,by simp [eq,inside],named,on⟩
        · exact ⟨b,by simp [eq],rfl,on⟩
  · rintro ⟨n,many,b,mem,named,on⟩
    obtain ⟨a,get⟩ : ∃ a, earliest bs n = some a := named ▸ written mem
    obtain ⟨called,p,s,split,before⟩ := List.find?_eq_some_iff_append.mp get
    simp only [decide_eq_true_eq] at called
    have clean : ∀ z ∈ p, z.name ≠ n := fun z mem => by simpa using before z mem
    have first (u : List graph.Capture) : earliest (p ++ a::u) n = some a := by
      have blank : earliest p n = none := by
        simpa [earliest,List.find?_eq_none] using clean
      rw [earliest_append,blank]
      simp [earliest,called]
    have later : ∃ c ∈ s, c.name = n ∧ (test a.mode || test c.mode) = true := by
      by_cases hit : test a.mode = true
      · have blank : p.filter (fun b => decide (b.name = n)) = [] := by
          simpa [List.filter_eq_nil_iff] using clean
        have some : 0 < (s.filter fun b => decide (b.name = n)).length := by
          rw [split,List.filter_append,blank] at many
          simp only [List.nil_append,List.filter_cons,called,decide_true,↓reduceIte,
            List.length_cons] at many
          omega
        obtain ⟨c,inside⟩ := List.exists_mem_of_length_pos some
        rw [List.mem_filter] at inside
        exact ⟨c,inside.1,by simpa using inside.2,by simp [hit]⟩
      · rw [split] at mem
        simp only [List.mem_append,List.mem_cons] at mem
        rcases mem with m | m | m
        · exact (clean b m named).elim
        · subst m
          exact (hit on).elim
        · exact ⟨b,m,named,by simp [on]⟩
    obtain ⟨c,inside,same,works⟩ := later
    obtain ⟨u,v,eq⟩ := List.append_of_mem inside
    refine ⟨p ++ a::u,c,v,by simp [split,eq],?_⟩
    rw [fires,same,first u]
    simpa using works

end

end RustM4.HeadRules
