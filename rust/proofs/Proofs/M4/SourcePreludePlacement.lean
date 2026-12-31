import Proofs.M4.ListedMembers

/-! Installing the prelude stores no expression and allocates bodies
without an assignment or an arm. Every member it adds names one of
them, including the Math pairs that share a body. One invariant
carries the three facts through the actual calls from any graph. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourcePreludePlacement

open Access.Root

section
variable {α : Type} {n : Nat} {P : α → Prop} {xs : List α}

/-- A condition on every entry of a table from address `n` on. -/
private def Beyond (n : Nat) (P : α → Prop) (xs : List α) : Prop :=
  ∀ (k : Nat) x, n ≤ k → xs[k]? = some x → P x

private theorem Beyond.start : Beyond xs.length P xs :=
  fun _ _ late read => absurd (List.getElem?_eq_some_iff.mp read).1 (Nat.not_lt.mpr late)

private theorem Beyond.push {y} (old : Beyond n P xs) (new : P y) : Beyond n P (xs ++ [y]) := by
  intro k x late read
  rcases Nat.lt_or_ge k xs.length with before | after
  · rw [List.getElem?_append_left before] at read
    exact old k x late read
  rw [List.getElem?_append_right after] at read
  exact List.mem_singleton.mp (List.mem_of_getElem? read) ▸ new

private theorem Beyond.set {i a y} (old : Beyond n P xs) (read : xs[i]? = some a)
    (keep : P a → P y) : Beyond n P (xs.set i y) := by
  intro k x late hit
  by_cases same : i = k
  · subst k
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at hit
    exact Option.some.inj hit ▸ keep (old i a late read)
  rw [List.getElem?_set_ne same] at hit
  exact old k x late hit

end

/-- A body that is no holder and refers to no other body through an arm. -/
private def Bare (b : graph.Algorithm) : Prop := b.assignment = none ∧ b.arms.val = []

/-- What an installation that began at `base` has established on reaching `g`. -/
private structure Placed (base g : graph.Graph) : Prop where
  nodes : g.nodes = base.nodes
  size : base.bodies.val.length ≤ g.bodies.val.length
  bodies : Beyond base.bodies.val.length Bare g.bodies.val
  members : Beyond base.members.val.length
    (fun q => base.bodies.val.length ≤ q.body.val) g.members.val

variable {base g h v : graph.Graph} {i j : graph.Instance}

-- Interning a name or storing a parameter list reaches none of these tables.
private theorem Placed.tables (ok : Placed base g) (names : graph.Names)
    (patterns : alloc.vec.Vec (alloc.vec.Vec graph.Pattern)) :
    Placed base {g with names, patterns} := ⟨ok.nodes,ok.size,ok.bodies,ok.members⟩

private theorem Placed.slot {k} (ok : Placed base g) (call : graph.Graph.slot g k = .ok (i,h)) :
    Placed base h ∧ base.bodies.val.length ≤ i.val := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have added := Host.pushedAny push
  refine ⟨⟨ok.nodes,?_,?_,ok.members⟩,ok.size⟩
  · change _ ≤ table.val.length
    rw [added,List.length_append]
    exact Nat.le_add_right_of_le ok.size
  change Beyond _ _ table.val
  rw [added]
  exact ok.bodies.push ⟨rfl,rfl⟩

-- The address may be old. Compare the new record with the one actually read there.
private theorem Placed.edit {a b back} (ok : Placed base g)
    (call : graph.Graph.edit g i = .ok (a,back)) (keep : Bare a → Bare b) :
    Placed base (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  refine ⟨ok.nodes,by rw [Lowering.put_length]; exact ok.size,?_,ok.members⟩
  simp only [Lowering.put,RustM3.write_val]
  exact ok.bodies.set read keep

private theorem Placed.member {word m} (ok : Placed base g)
    (fresh : base.bodies.val.length ≤ j.val) (call : prelude.member g i word j = .ok (m,h)) :
    Placed base h := by
  unfold prelude.member graph.Graph.declare at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have added : Placed base {g with members := table} := by
    refine ⟨ok.nodes,ok.size,ok.bodies,?_⟩
    change Beyond _ _ table.val
    rw [Host.pushedAny push]
    exact ok.members.push fresh
  exact added.edit edit id

-- Each native callable allocates its body, stores its parameter list and then links the two.
private theorem Placed.native {k xs ps a back} (ok : Placed base g)
    (slot : graph.Graph.slot g (.Native k) = .ok (i,h))
    (list : graph.Graph.signature h xs = .ok (ps,v))
    (edit : graph.Graph.edit v i = .ok (a,back)) :
    Placed base (back {a with parameters := ps}) ∧ base.bodies.val.length ≤ i.val := by
  obtain ⟨made,fresh⟩ := ok.slot slot
  unfold graph.Graph.signature at list
  obtain ⟨_,_,list⟩ := returned list
  obtain ⟨_,_,list⟩ := returned list
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective list)
  exact ⟨(made.tables _ _).edit edit id,fresh⟩

-- Each of the three parameters is optional. A present one interns its name.
private theorem Placed.signature {k a b c} (ok : Placed base g)
    (call : prelude.signature g k a b c = .ok (i,h)) :
    Placed base h ∧ base.bodies.val.length ≤ i.val := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨x,_,_⟩,first,call⟩ := returned call
  have one : Placed base x := by
    cases flag
    · iterate 5 obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      exact ok.tables _ _
    cases Result.ok_injective first
    exact ok
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨y,_⟩,second,call⟩ := returned call
  have two : Placed base y := by
    cases flag
    · iterate 3 obtain ⟨_,_,second⟩ := returned second
      cases Result.ok_injective second
      exact one.tables _ _
    cases Result.ok_injective second
    exact one
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,_⟩,third,call⟩ := returned call
  have three : Placed base z := by
    cases flag
    · iterate 3 obtain ⟨_,_,third⟩ := returned third
      cases Result.ok_injective third
      exact two.tables _ _
    cases Result.ok_injective third
    exact two
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact three.native slot list edit

private theorem Placed.register {word k a b c m} (ok : Placed base g)
    (call : prelude.register g i word k a b c = .ok (m,h)) : Placed base h := by
  unfold prelude.register at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨made,fresh⟩ := (ok.tables names _).signature make
  exact made.member fresh call

private theorem Placed.math {long short a b} (ok : Placed base g)
    (call : prelude.math g i j long short a b = .ok h) : Placed base h := by
  simp only [prelude.math,lift,bind_ok] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,canonical,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨made,fresh⟩ := ok.signature make
  have first := (made.tables names _).member fresh canonical
  exact (first.tables lower _).member fresh plain

private theorem Placed.operation {op} (ok : Placed base g)
    (call : prelude.operation g i op = .ok h) : Placed base h := by
  unfold prelude.operation at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  -- The parameter loop returns only names and patterns.
  obtain ⟨⟨names,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨made,fresh⟩ := (ok.tables names _).native slot list edit
  exact made.member fresh publish

private theorem next {α : Type} {m : Result α} {f : α → Result graph.Graph}
    (arena : α → graph.Graph) (step : Returns (fun a => Placed base (arena a)) m)
    (tail : ∀ a, Placed base (arena a) → Returns (Placed base) (f a)) :
    Returns (Placed base) (Aeneas.Std.bind m f) := by
  intro h call
  obtain ⟨a,first,rest⟩ := returned call
  exact tail a (step a first) h rest

private theorem Placed.builtins (ok : Placed base g) :
    Returns (Placed base) (prelude.builtins g i) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat refine next Prod.snd (fun _ call => ok.register call) fun _ ok => ?_
  intro h call
  cases Result.ok_injective call
  exact ok

private theorem Placed.mathematics (ok : Placed base g) :
    Returns (Placed base) (prelude.mathematics g i j) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat refine next id (fun _ call => ok.math call) fun _ ok => ?_
  exact fun _ call => ok.math call

private theorem operations (i : graph.Instance) : ∀ it g, Placed base g →
    Returns (Placed base) (prelude.install_loop it g i) := by
  apply prelude.install_loop.fixpoint_induct i
    (motive := fun loop => ∀ it g, Placed base g → Returns (Placed base) (loop it g))
  · frame_admissible
  intro loop ih it g ok h call
  obtain ⟨⟨head,_⟩,_,call⟩ := returned call
  cases head with
  | none =>
    cases Result.ok_injective call
    exact ok
  | some op =>
    obtain ⟨_,put,call⟩ := returned call
    exact ih _ _ (ok.operation put) h call

private theorem installed {ops p} (call : prelude.install g ops = .ok (p,h)) : Placed g h := by
  simp only [prelude.install,lift,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,standard,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨_,_⟩,space,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,extra,call⟩ := returned call
  -- Only names follow the host operations.
  iterate 4 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have owner := (Placed.slot ⟨rfl,le_rfl,.start,.start⟩ first).1
  obtain ⟨made,fresh⟩ := ((owner.builtins _ standard).register load).slot space
  have math := (made.tables names _).member fresh key
  exact (operations _ _ _ (math.mathematics _ pairs) _ extra).tables _ _

end SourcePreludePlacement

/-- The starting graph is arbitrary. What happens to its own slots is a separate question. -/
theorem source_prelude_placement {g h : graph.Graph} {ops : Slice prelude.Operation}
    {p : prelude.Prelude} (call : prelude.install g ops = .ok (p,h)) :
    h.nodes = g.nodes ∧
    (∀ (k : Nat) b, g.bodies.val.length ≤ k → h.bodies.val[k]? = some b →
      b.assignment = none ∧ b.arms.val = []) ∧
    ∀ (m : graph.Member) q, g.members.val.length ≤ m.val →
      h.members.val[m.val]? = some q → g.bodies.val.length ≤ q.body.val :=
  have all := SourcePreludePlacement.installed call
  ⟨all.nodes,all.bodies,fun m => all.members m.val⟩

end RustM4.SourceAdmission
