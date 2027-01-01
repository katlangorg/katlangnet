import Proofs.M4.SourceWrittenSurveyDetector

/-! Replacement sets both detected and rewritten addresses, while
preserving origins. Publishing the levels only extends the tables. -/

namespace RustM4.Configured.SourceWrittenSurvey.Detection

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledRewriting (place_edit)
open SourceScheduledResolution (Whole)
open SourceScheduledSettlement (iter_runs finishes)
open SourceSettling (Placed Grows Ready)
open SourceScheduledChecks (Deep)
open SourceLocating (Steady Out Origins before stamped replaced_entry)
open Access.Root (appended)

variable {b g h c : graph.Graph} {m u v : overlay.Map} {s : scope.Scopes}
  {n o : graph.Node} {k : Nat} {f : «structure».Facts} {d : Forest b}

open Lean Elab Term Meta in
/-- Use the individual table operations in the existing detection proof. -/
local elab "level_step% " path:ident+ : term => do
  let mut owner := ``SourceSettling.detection_fits
  for part in #[mkIdent `levels_of,mkIdent `level_of] ++ path do
    let some proof := (← getConstInfo owner).value? true
      | throwError "expected a proof for {owner}"
    let #[decl] := proof.getUsedConstants.filter (fun n => isPrivateName n &&
        n.getPrefix ++ part.getId == n) | throwError "expected one {part} in {owner}"
    owner := decl
  mkConstWithFreshMVarLevels owner

private theorem Copies.later (fit : Copies d m g) (grow : Grows g h) : Copies d m h :=
  ⟨fit.grow.trans grow,fit.own,fun n z k deep out =>
    (fit.outputs n z k deep out).later (Steady.refl _).origins grow⟩

private theorem Copies.settle (fit : Copies d m g) (done : Next d m g n o u h)
    {p q : overlay.Place} (read : u.places.val[n.val]? = some p)
    (write : v.places.val = u.places.val.set n.val q)
    (one : q.rewritten = o) (two : q.detected = o) (three : q.origin = p.origin) :
    Copies d v h := by
  have short := (List.getElem?_eq_some_iff.mp read).choose
  have grown := fit.grow.trans done.grow
  have spot : ∀ i : Nat, i ≠ n.val → v.places.val[i]? = u.places.val[i]? := by
    intro i ne
    rw [write,List.getElem?_set_ne (Ne.symm ne)]
  have spot' : v.places.val[n.val]? = some q := by
    rw [write,List.getElem?_set_self short]
  have origins : Origins u v := by
    intro i x old
    by_cases same : i = n.val
    · subst same
      cases Option.some.inj (read.symm.trans old)
      exact ⟨q,spot',three⟩
    exact ⟨x,by rw [spot i same]; exact old,rfl⟩
  have both : Origins m v := fun i x old => by
    obtain ⟨y,now,_,_,a⟩ := done.kept i x old
    obtain ⟨z,now,b⟩ := origins i y now
    exact ⟨z,now,b.trans a⟩
  refine ⟨grown,fun x low => ?_,fun x z k deep out => ?_⟩
  · obtain ⟨y,old,origin,same⟩ := fit.own x low
    obtain ⟨y',now,a,b,c⟩ := done.kept _ _ old
    by_cases eq : x = n
    · subst x
      cases Option.some.inj (read.symm.trans now)
      exact ⟨_,spot',three.trans (c.trans origin),one.trans two.symm⟩
    exact ⟨_,by rw [spot _ fun eq' => eq (UScalar.eq_of_val_eq eq')]; exact now,
      c.trans origin,a.trans (same.trans b.symm)⟩
  obtain ⟨y,now,rfl⟩ := out
  by_cases same : x = n
  · subst same
    cases Option.some.inj (spot'.symm.trans now)
    rw [one]
    exact (done.copy k deep).later origins (.refl h)
  rw [spot _ fun eq => same (UScalar.eq_of_val_eq eq)] at now
  obtain ⟨y0,old,_⟩ := fit.own x deep.low
  obtain ⟨y1,now',a,_,_⟩ := done.kept _ _ old
  cases Option.some.inj (now.symm.trans now')
  rw [a]
  exact (fit.outputs x _ k deep ⟨y0,old,rfl⟩).later both done.grow

private theorem occurrences_of (ready : Ready b s)
    (vs : alloc.vec.Vec graph.Node) (used : ∀ n ∈ vs.val, Placed s n) :
    ∀ (i : Nat) (w : Usize) m g r, w.val = i → Copies d m g →
      overlay.Map.level_loop0 m g f s vs w = .ok r →
        Copies d r.1 r.2 := by
  have low : ∀ n, Placed s n → n.val < b.nodes.val.length := fun n here => by
    cases ready.whole n here with
    | intro read _ _ _ => exact (List.getElem?_eq_some_iff.mp read).choose
  intro i
  induction i with
  | zero =>
    intro w m g r zero fit run
    rw [overlay.Map.level_loop0.eq_def,ite_eq_right (by scalar_tac)] at run
    cases Result.ok_injective run
    exact fit
  | succ i ih =>
    intro w m g r size fit run
    rw [overlay.Map.level_loop0.eq_def,ite_eq_left (by scalar_tac)] at run
    have less : (core.num.Usize.saturating_sub w 1#usize).val = i := by
      rw [RustM3.sub_val]
      simp [size]
    simp only [lift,bind_ok,fetch,deref_val] at run
    cases read : vs.val[(core.num.Usize.saturating_sub w 1#usize).val]? with
    | none =>
      rw [read] at run
      exact ih _ m g r less fit run
    | some n =>
      rw [read] at run
      dsimp only at run
      have here := used n (List.mem_of_getElem? read)
      obtain ⟨⟨new,u,g1⟩,step,run⟩ := returned run
      have done := detected fit (ready.whole n here) step
      simp only [uncurry_apply_pair] at run
      obtain ⟨o,_,run⟩ := returned run
      obtain ⟨⟨m2,z⟩,pick,last⟩ := returned run
      have same : m2.places = u.places ∧ z = new := by
        cases o with
        | none =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
          exact ⟨rfl,rfl⟩
        | some o =>
          obtain ⟨⟨_,_⟩,_,pick⟩ := returned pick
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
          exact ⟨rfl,rfl⟩
      obtain ⟨places,rfl⟩ := same
      simp only [alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit,places] at last
      obtain ⟨p,old,_⟩ := fit.own n (low n here)
      obtain ⟨q,now,_⟩ := done.kept _ _ old
      rw [now] at last
      simp only [bind_ok] at last
      obtain ⟨u2,put,last⟩ := returned last
      obtain ⟨q',at_,write⟩ := replaced_entry put
      have inner := (List.getElem?_eq_some_iff.mp now).choose
      change (RustM3.write u.places n {q with detected := z}).val[n.val]? = some q' at at_
      change u2.places.val =
        (RustM3.write u.places n {q with detected := z}).val.set n.val _ at write
      rw [RustM3.write_val,List.getElem?_set_self inner] at at_
      cases Option.some.inj at_
      rw [RustM3.write_val,List.set_set] at write
      have fit1 := fit.settle done now write rfl rfl rfl
      exact ih _ u2 g1 r less fit1 last

private theorem level_of (ready : Ready b s) {id : graph.Instance} {r}
    (fit : Copies d m g)
    (run : overlay.Map.level m g f s id = .ok r) :
    Copies d r.1 r.2 := by
  unfold overlay.Map.level at run
  obtain ⟨l,at_,run⟩ := returned run
  have read := (SourceScheduledTables.level_iff _).mp at_
  obtain ⟨⟨u,g1⟩,first,run⟩ := returned run
  have fit1 := occurrences_of ready l.occurrences
    (fun n hit => ⟨l,List.mem_of_getElem? read,hit⟩) _ _ m g _ rfl fit first
  simp only [uncurry_apply_pair] at run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs l.written)
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨⟨g2,id'⟩,second,last⟩ := returned run
  obtain ⟨grow2,_,_,_⟩ := (level_step% holders_of) l.written.val it g1 id _ pending second
  obtain ⟨g3,third,last⟩ := returned last
  obtain ⟨grow3,_,_⟩ := (level_step% published) third
  have fit3 := fit1.later (grow2.trans grow3)
  obtain ⟨x,found,last⟩ := returned last
  obtain ⟨e,_,last⟩ := returned last
  split at last
  · cases Result.ok_injective last
    exact fit3
  obtain ⟨it2,start2,last⟩ := returned last
  obtain ⟨list,build,last⟩ := returned last
  obtain ⟨⟨new,g4⟩,sign,last⟩ := returned last
  unfold graph.Graph.signature at sign
  obtain ⟨back,loop,sign⟩ := returned sign
  obtain ⟨ps,push,sign⟩ := returned sign
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective sign)
  obtain ⟨⟨a,put⟩,edit,last⟩ := returned last
  cases Result.ok_injective last
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  have grow4 : Grows g3 (Lowering.put {g3 with patterns := ps} id'
      {a with parameters := alloc.vec.Vec.len g3.patterns}) :=
    Grows.trans (h := {g3 with patterns := ps})
      ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩ (by
        refine ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,?_⟩
        change (RustM3.write g3.bodies id' _).val.length = _
        rw [RustM3.write_val,List.length_set])
  exact fit3.later grow4

private theorem levels_of (ready : Ready b s) :
    ∀ (ids : List graph.Instance) (it : core.slice.iter.Iter graph.Instance) (m : overlay.Map)
      (g : graph.Graph) r, Rest it ids → Copies d m g →
      overlay.Map.detect_loop it m g f s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads = .ok r →
        Copies d r.1 r.2 := by
  intro ids
  induction ids with
  | nil =>
    intro it m g r pending fit run
    rw [overlay.Map.detect_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact fit
  | cons id ids ih =>
    intro it m g r pending fit run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.detect_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨u,h⟩,level,run⟩ := returned run
    have fit1 := level_of ready fit level
    exact ih next u h r later fit1 run

private theorem loaded {x : overlay.Map}
    (own : ∀ n : graph.Node, n.val < b.nodes.val.length →
      ∃ p, x.places.val[n.val]? = some p ∧ p.origin = .Written n)
    (deep : Deep b k n) : Copy d x b n n := by
  induction deep with
  | @intro h n e xs read list deep ih =>
    obtain ⟨p,place,origin⟩ := own n (List.getElem?_eq_some_iff.mp read).choose
    apply Copy.node read list (.source place origin) read list
    clear list deep
    induction xs with
    | nil => exact .nil
    | cons x xs more =>
      exact .cons ⟨ih x List.mem_cons_self,rfl⟩ (more (fun _ hit => ih _ (List.mem_cons_of_mem _ hit)))

theorem from_empty (d : Forest b) (ready : Ready b s) {old : overlay.Map} {x}
    (blank : overlay.Map.empty = .ok old) (extend : overlay.Map.extend old b = .ok x)
    (run : overlay.Map.detect x b f s = .ok (m,g)) : Copies d m g := by
  obtain ⟨_,again,place⟩ := _root_.RustM4.Configured.fresh_map b blank
  cases Result.ok_injective (extend.symm.trans again)
  have none : old.places.val = [] := by
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    cases Result.ok_injective blank
    rfl
  have fresh := fun n : graph.Node => place.fresh n (by simp [none])
  have self : ∀ {n : graph.Node} {p}, n.val < b.nodes.val.length →
      x.places.val[n.val]? = some p → p.rewritten = n ∧ p.detected = n := by
    intro n p low read
    cases Option.some.inj (read.symm.trans (fresh n low))
    exact ⟨rfl,rfl⟩
  have start : Copies d x b := by
    refine ⟨.refl _,fun n low => ⟨_,fresh n low,rfl,rfl⟩,?_⟩
    rintro n z k deep ⟨p,hit,rfl⟩
    rw [(self deep.low hit).1]
    exact loaded (fun z low => ⟨_,fresh z low,rfl⟩) deep
  unfold overlay.Map.detect at run
  obtain ⟨it,begun,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs s.order)
  cases Result.ok_injective (again.symm.trans begun)
  exact levels_of ready s.order.val it x b _ pending start run

end RustM4.Configured.SourceWrittenSurvey.Detection
