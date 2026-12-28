import Proofs.M4.HeadFamily
import Proofs.M4.AliasTransfer

/-! Skipping a passing occurrence preserves validity whenever its
external alias lookups agree. The enclosing name affects refusal only. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

variable {g : graph.Graph} {keep : graph.Instance → Bool} {f : Frame} {fs cs : List Frame}
  {v : admission.Verdict}

/-- An occurrence whose whole subtree breaks no rule. -/
inductive Passes (g : graph.Graph) (keep : graph.Instance → Bool) : Frame → Prop where
  | intro {f : Frame} {cs : List Frame} : Fault g keep f none → Below g keep f cs →
      (∀ c ∈ cs, Passes g keep c) → Passes g keep f

/-- An occurrence that is refused, whatever follows it. -/
def Fails (g : graph.Graph) (keep : graph.Instance → Bool) (f : Frame) (v : admission.Verdict) : Prop :=
  ∀ fs, Judges g keep (f::fs) v

theorem all_judge (each : ∀ c ∈ cs, ∀ fs v, Judges g keep fs v → Judges g keep (c::fs) v)
    (rest : Judges g keep fs v) : Judges g keep (cs ++ fs) v := by
  induction cs with
  | nil => simpa using rest
  | cons c cs ih =>
    exact each c List.mem_cons_self _ _ (ih fun x m => each x (List.mem_cons_of_mem _ m))

theorem Passes.judges (h : Passes g keep f) : ∀ fs v, Judges g keep fs v → Judges g keep (f::fs) v := by
  induction h with
  | intro fault below _ ih =>
    intro fs v rest
    exact .pass fault below (all_judge ih rest)

theorem fails_below {c : Frame} {before after : List Frame} (fault : Fault g keep f none)
    (below : Below g keep f (before ++ c::after)) (calm : ∀ x ∈ before, Passes g keep x)
    (bad : Fails g keep c v) : Fails g keep f v := by
  intro fs
  refine .pass fault below ?_
  rw [List.append_assoc]
  exact all_judge (fun x m => (calm x m).judges) (bad _)

/-- The part of a context that a part can depend on. -/
def settle (g : graph.Graph) : Part → Path → Path
  | .Body i, p => outside g i p
  | .Level _, _ => []
  | _, p => p

theorem grouped_name {n n' : Option graph.Name} {xs : List Clause} (h : grouped n xs = none) :
    grouped n' xs = none := by
  unfold grouped at h ⊢
  split at h
  · cases h
  next one =>
    rw [ite_eq_right one]
    split at h
    · cases h
    next =>
      split at h
      · cases h
      next three =>
        rw [ite_eq_right three]
        split at h
        · cases h
        next four =>
          rw [ite_eq_right four]
          split at h
          · cases h
          next five =>
            rw [ite_eq_right five]
            split at h
            · cases h
            next six =>
              rw [ite_eq_right six]
              simpa using h

theorem Breaks.move {V : Part → Prop} {free : Uses} (r : Reach g keep V free)
    {i : graph.Instance} {p p' : Path} {n n' : Option graph.Name}
    {out : Option admission.Verdict} (h : Breaks g keep i p n out) (calm : out = none)
    (here : V (.Body i)) (same : Agree g V free (.Body i) p p') :
    Breaks g keep i p' n' none := by
  cases h with
  | ordinary stored kind get unfold row => exact calm ▸ .ordinary stored kind get unfold row
  | family stored kind all => exact grouped_name (n' := n') calm ▸ .family stored kind all
  | native stored kind => exact .native stored kind
  | shape => cases calm
  | @chain t e out tar get shape chain =>
    cases out with
    | none => exact .chain tar get shape (chain.move r here same)
    | some => cases calm

theorem mem_below {p : Path} {names : List graph.Name} {n : Option graph.Name} {arcs : List Arc}
    {c : Frame} : c ∈ below p names n arcs ↔ ∃ (k : Nat) (e : Arc), arcs[k]? = some e ∧
      c = ⟨e.part,p,match e.part, k with
        | .Body _, .succ k => (names[k]?).or n
        | _, _ => n⟩ := by
  simp only [below,List.mem_mapIdx]
  constructor
  · rintro ⟨k,lt,eq⟩
    exact ⟨k,arcs[k],List.getElem?_eq_getElem lt,eq.symm⟩
  · rintro ⟨k,e,get,eq⟩
    obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp get
    exact ⟨k,lt,by rw [same];exact eq.symm⟩

/-- A frame below another one has a twin for another context and name. -/
theorem twin {p p' : Path} {names : List graph.Name} {n n' : Option graph.Name} {arcs : List Arc}
    {c : Frame} (mem : c ∈ below p' names n' arcs) :
    c.path = p' ∧ ∃ c' ∈ below p names n arcs, c'.part = c.part ∧ c'.path = p := by
  obtain ⟨k,e,get,rfl⟩ := mem_below.mp mem
  exact ⟨rfl,_,mem_below.mpr ⟨k,e,get,rfl⟩,rfl,rfl⟩

theorem Passes.move {V : Part → Prop} {free : Uses} (r : Reach g keep V free) (h : Passes g keep f)
    (here : V f.part) : ∀ p' n', Agree g V free f.part f.path p' →
      Passes g keep ⟨f.part,p',n'⟩ := by
  induction h with
  | @intro f cs fault below' _ ih =>
    intro p' n' same
    -- A child keeps its verdict if the contexts above it agree.
    have down {q q' : Path} {names : List graph.Name} {l l' : Option graph.Name} {arcs : List Arc}
        (eq : cs = HostRules.below q names l arcs)
        (agree : ∀ c ∈ cs, Agree g V free c.part q q') :
        ∀ c ∈ HostRules.below q' names l' arcs, Passes g keep c := by
      intro c mem
      obtain ⟨path,c',mem',part,path'⟩ := twin (p := q) (n := l) mem
      rw [←eq] at mem'
      have := ih c' mem' (r.closed here below' mem') c.path c.title (by
        rw [path,path']
        exact agree c' mem')
      rwa [part] at this
    cases below' with
    | @body i p n a arcs names stored live children named =>
      have fault' : Fault g keep ⟨.Body i,p',n'⟩ none := by
        have key : ∀ {out : Option admission.Verdict}, Fault g keep ⟨.Body i,p,n⟩ out →
            out = none → Fault g keep ⟨.Body i,p',n'⟩ none := by
          intro out bad eq
          cases bad with
          | body stored' live' breaks => exact .body stored' live' (breaks.move r eq here same)
          | waiting stored' wait =>
            rw [stored] at stored'
            cases stored'
            rw [live] at wait
            cases wait
          | other no => exact (no i rfl).elim
        exact key fault rfl
      refine .intro fault' (.body stored live children named) (down rfl ?_)
      intro c mem
      exact same.child r here fun n used => r.under here (.body stored live children named) mem used
    | @waiting i p n a stored wait =>
      refine .intro (.waiting stored wait) (.waiting stored wait) ?_
      intro c mem
      have := ih c mem (r.closed here (.waiting stored wait) mem) c.path c.title (.refl _)
      simpa using this
    | @level q p n v a around arcs names stored view children named context =>
      refine .intro (.other (by simp)) (.level stored view children named context) ?_
      intro c mem
      have := ih c mem (r.closed here (.level (n := n) (p := p) stored view children named context) mem)
        c.path c.title (.refl _)
      simpa using this
    | @expr k p n arcs children =>
      refine .intro (.other (by simp)) (.expr children) (down rfl ?_)
      intro c mem
      exact same.restrict fun _ used => r.up here (.expr children) mem (by simp) (by simp) used
    | @rows q b p n arcs children =>
      refine .intro (.other (by simp)) (.rows children) (down rfl ?_)
      intro c mem
      exact same.restrict fun _ used => r.up here (.rows children) mem (by simp) (by simp) used
    | head => exact .intro (.other (by simp)) .head (by simp)
    | patterns => exact .intro (.other (by simp)) .patterns (by simp)

/-- A bound on the depth below a part. -/
inductive Tall (kids : Part → Part → Prop) : Nat → Part → Prop where
  | intro {h p} : (∀ q, kids p q → Tall kids h q) → Tall kids (h+1) p

theorem Tall.more {kids : Part → Part → Prop} {h h' : Nat} {p : Part} (t : Tall kids h p)
    (le : h ≤ h') : Tall kids h' p := by
  induction t generalizing h' with
  | @intro h p _ ih =>
    obtain ⟨k,rfl⟩ : ∃ k, h' = k+1 := ⟨h'-1,by omega⟩
    exact .intro fun q edge => ih q edge (by omega)

theorem Tall.all {kids : Part → Part → Prop} {ps : List Part} (each : ∀ p ∈ ps, ∃ h, Tall kids h p) :
    ∃ h, ∀ p ∈ ps, Tall kids h p := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨a,one⟩ := each p List.mem_cons_self
    obtain ⟨b,rest⟩ := ih fun q mem => each q (List.mem_cons_of_mem _ mem)
    refine ⟨max a b,fun q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|mem
    · exact one.more (le_max_left _ _)
    · exact (rest q mem).more (le_max_right _ _)

end RustM4.HostRules
