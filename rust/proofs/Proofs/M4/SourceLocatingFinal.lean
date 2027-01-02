import Proofs.M4.SourceLocatingKeeping
import Proofs.M4.SourceScheduledRewriting

/-! The rewrite replaces only the copies of the occurrences that the selection keeps. An open
expression is none of them. So every entry of an open row stays final while the bodies are
rewritten and published. -/

namespace RustM4.Configured.SourceLocating

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceSettling (Placed Grows)
open SourceScheduledSettlement (iter_runs finishes via)
open SourceScheduledRewriting

/-- The map keeps the source of every old place, and its copy outside `K`. -/
structure Drift (K : graph.Node → Prop) (m u : overlay.Map) : Prop where
  origins : Origins m u
  copies : ∀ (z : graph.Node) p, ¬ K z → m.places.val[z.val]? = some p →
    ∃ q, u.places.val[z.val]? = some q ∧ q.rewritten = p.rewritten ∧ q.origin = p.origin

/-- The bodies keep the handles of their open rows. -/
def Lasting (g h : graph.Graph) : Prop := ∀ (i : Nat) x, g.bodies.val[i]? = some x →
  ∃ y, h.bodies.val[i]? = some y ∧ y.opens = x.opens

/-- The entries of the open rows are final, and none of them will be rewritten. -/
structure Final (b : graph.Graph) (s : scope.Scopes) (T : graph.Node → Prop) (D : Nat)
    (K : graph.Node → Prop) (m : overlay.Map) (g : graph.Graph) : Prop where
  apart : ∀ z, K z → ∃ p, m.places.val[z.val]? = some p ∧ ∀ q, p.origin = .Written q → ¬ T q
  own : ∀ n, T n → ∃ p, m.places.val[n.val]? = some p ∧ p.origin = .Written n
  tops : ∀ n z, T n → Out m n z → Top b s T D m g z
  opened : Opened b s T D m g

section

variable {b g h : graph.Graph} {s : scope.Scopes} {T K : graph.Node → Prop} {D : Nat}
  {m u : overlay.Map} {n : graph.Node} {id : graph.Instance}

private theorem Lasting.refl (g : graph.Graph) : Lasting g g := fun _ x read => ⟨x,read,rfl⟩

private theorem Lasting.trans {k : graph.Graph} (one : Lasting g h) (two : Lasting h k) :
    Lasting g k := by
  intro i x read
  obtain ⟨y,read,a⟩ := one i x read
  obtain ⟨z,read,b⟩ := two i y read
  exact ⟨z,read,b.trans a⟩

theorem Drift.refl (K : graph.Node → Prop) (m : overlay.Map) : Drift K m m :=
  ⟨(Steady.refl m).origins,fun _ p _ read => ⟨p,read,rfl,rfl⟩⟩

private theorem edited {a back} (edit : graph.Graph.edit g id = .ok (a,back))
    (x : graph.Algorithm) (same : x.opens = a.opens) : Lasting g (back x) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  intro i y here
  change ∃ z, (RustM3.write g.bodies id x).val[i]? = some z ∧ _
  rw [RustM3.write_val]
  by_cases eq : id.val = i
  · subst eq
    cases Option.some.inj (read.symm.trans here)
    exact ⟨x,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,same⟩
  exact ⟨y,by rw [List.getElem?_set_ne eq]; exact here,rfl⟩

private theorem Final.free (fit : Final b s T D K m g) {z : graph.Node}
    (top : Top b s T D m g z) : ¬ K z := by
  intro here
  obtain ⟨p,read,⟨q,origin,mem⟩,_⟩ := top
  obtain ⟨p',read',far⟩ := fit.apart z here
  cases Option.some.inj (read.symm.trans read')
  exact far q origin mem

/-- A step that replaces copies only inside `K` keeps the open rows final. -/
theorem Final.move (fit : Final b s T D K m g) (drift : Drift K m u) (grow : Grows g h)
    (lasting : Lasting g h) : Final b s T D K u h := by
  have later : ∀ z, Top b s T D m g z → Top b s T D u h z := by
    intro z top
    have free := fit.free top
    obtain ⟨p,read,⟨q,origin,mem⟩,tree,way⟩ := top
    obtain ⟨p',now,one,two⟩ := drift.copies z p free read
    exact ⟨p',now,⟨q,two.trans origin,mem⟩,tree.later drift.origins grow,
      way.imp_right fun ⟨low,same⟩ => ⟨low,one.trans same⟩⟩
  refine ⟨fun z here => ?_,fun n mem => ?_,fun n z mem out => ?_,fun i mem => ?_⟩
  · obtain ⟨p,read,far⟩ := fit.apart z here
    obtain ⟨q,now,same⟩ := drift.origins _ p read
    exact ⟨q,now,same ▸ far⟩
  · obtain ⟨p,read,origin⟩ := fit.own n mem
    obtain ⟨q,now,same⟩ := drift.origins _ p read
    exact ⟨q,now,same.trans origin⟩
  · obtain ⟨p,read,origin⟩ := fit.own n mem
    have free : ¬ K n := fun here => by
      obtain ⟨p',read',far⟩ := fit.apart n here
      cases Option.some.inj (read.symm.trans read')
      exact far n origin mem
    obtain ⟨q,now,same,_⟩ := drift.copies n p free read
    obtain ⟨q',again,rfl⟩ := out
    cases Option.some.inj (now.symm.trans again)
    exact later _ (fit.tops n _ mem ⟨p,read,same⟩)
  · obtain ⟨x,v,body,row,all⟩ := fit.opened i mem
    obtain ⟨y,now,same⟩ := lasting _ x body
    exact ⟨y,v,now,by rw [same]; exact before grow.rows row,fun z hit => later z (all z hit)⟩

private theorem occurred {r c i z p} (fit : Final b s T D K m g) (here : K n)
    (run : rewrite.Rewrites.occurrence r g m s c (i,n) z = .ok p) (grow : Grows g p.2.1)
    (bodies : p.2.1.bodies = g.bodies) : Final b s T D K p.2.2.1 p.2.1 := by
  obtain ⟨w,o,kept,put⟩ := Keeping.occurrence run
  obtain ⟨q,old,write⟩ := replaced_entry put
  change p.2.2.1.places.val = _ at write
  refine fit.move ⟨fun i x read => ?_,fun y x free read => ?_⟩ grow fun i x read =>
    ⟨x,by rw [bodies]; exact read,rfl⟩
  · obtain ⟨x',now,_,_,same⟩ := kept i x read
    by_cases eq : n.val = i
    · subst eq
      cases Option.some.inj (old.symm.trans now)
      exact ⟨{q with rewritten := o},
        by rw [write,List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).choose],same⟩
    exact ⟨x',by rw [write,List.getElem?_set_ne eq]; exact now,same⟩
  · obtain ⟨x',now,one,_,two⟩ := kept _ x read
    have ne : n.val ≠ y.val := fun eq => free (UScalar.eq_of_val_eq eq ▸ here)
    exact ⟨x',by rw [write,List.getElem?_set_ne ne]; exact now,one,two⟩

private theorem publish (fit : Final b s T D K m g)
    (run : overlay.Map.publish m g id = .ok h) : Final b s T D K m h := by
  obtain ⟨grow,_,opened⟩ := published fit.tops fit.opened run
  exact ⟨fit.apart,fit.own,fun n z mem out => (fit.tops n z mem out).later (.refl m) grow,opened⟩

private theorem holders : ∀ (zs : List scope.Row) (it : core.slice.iter.Iter scope.Row)
    (g : graph.Graph) (prev : graph.Instance) r, Rest it zs → Final b s T D K m g →
      rewrite.Rewrites.body_loop2 it g m id prev = .ok r → Final b s T D K m r := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev r pending fit run
    rw [rewrite.Rewrites.body_loop2.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact fit
  | cons z zs ih =>
    intro it g prev r pending fit run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [rewrite.Rewrites.body_loop2.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · obtain ⟨g1,put,run⟩ := returned run
        exact ih next g1 _ r later (publish fit put) run
      exact ih next g _ r later fit run
    exact ih next g _ r later fit run

/-- A new parameter list leaves the open rows alone. -/
private theorem installed {w : rewrite.Rewrites} {c mt r}
    (run : rewrite.Rewrites.install w g c id mt = .ok r) : Lasting g r.2.1 := by
  unfold rewrite.Rewrites.install at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl g
  | some k =>
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl g
    | some plan =>
      dsimp only at run
      obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        cases Result.ok_injective run
        exact edited edit _ rfl
      cases Result.ok_injective run
      exact edited edit _ rfl

/-- An alias has no output of its own. Its open rows stay. -/
theorem aliased {f : «structure».Facts} {c r}
    (run : rewrite.alias g m f c id = .ok r) : Lasting g r := by
  unfold rewrite.alias at run
  obtain ⟨⟨_,e⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl g
  | some target =>
    dsimp only at run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    swap
    · cases Result.ok_injective run; exact .refl g
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    swap
    · cases Result.ok_injective run; exact .refl g
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact .refl g
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨a1,_⟩,edit,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨a2,_⟩,again,run⟩ := returned run
      cases Result.ok_injective run
      exact (edited edit {a1 with kind := .Alias _ _ _} rfl).trans
        (edited again {a2 with output := 0#usize} rfl)
    · obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact .refl g
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact .refl g
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨a1,_⟩,edit,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨a2,_⟩,again,run⟩ := returned run
      cases Result.ok_injective run
      exact (edited edit {a1 with kind := .Alias _ _ _} rfl).trans
        (edited again {a2 with output := 0#usize} rfl)

end

section

variable {b g h k p : graph.Graph} {m u v t : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c z e d D : Nat} {w : rewrite.Rewrites}
  {s : signature.Selection} {sc : scope.Scopes} {f : «structure».Facts}
  {used : graph.Instance → Prop} {id : graph.Instance} {T K : graph.Node → Prop}

/-- A program over another one only grows its tables. -/
theorem grows_of (over : Under g h) : Grows g h :=
  ⟨over.nodes,over.rows,over.links,over.stable.names,over.count⟩

private theorem kept_rows (loose : Loose Q) (q : Reaches h sc used) (lists : Readable h)
    (choose : Elected h s) (base : Inside h) (mine : used id) (low : id.val < h.bodies.val.length)
    (fit : 72057594306363392 ≤ Usize.max) (order : alloc.vec.Vec graph.Node)
    (all : ∀ n ∈ order.val, n.val < h.nodes.val.length) (chosen : ∀ n ∈ order.val, K n) :
    ∀ (d : Nat) (j : Usize) (t : rewrite.Rewrites) (g : graph.Graph) (m : overlay.Map)
      (mt : budget.Meter) (z : Nat) out,
      j.val = d → d ≤ order.val.length → g.patterns = h.patterns →
      State Q h x y m g (i + d * nodesEach) (r + d * rowsEach) (c + d) → Noted g t z →
      Titled m g → z + d * entriesEach ≤ Usize.max → Final b sc T D K m g →
      rewrite.Rewrites.body_loop1 t g m sc s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted id mt.work mt.reads mt.entries mt.storage
        mt.max_work mt.max_reads mt.max_entries mt.max_storage mt.failure mt.cancel_at order j =
        .ok out →
      Final b sc T D K out.2.2.1 out.2.1 := by
  intro d
  induction d with
  | zero =>
    intro j t g m mt z out zero _ _ _ _ _ _ final run
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_right (by scalar_tac)] at run
    cases Result.ok_injective run
    exact final
  | succ d ih =>
    intro j t g m mt z out size few same p note titled room final run
    have each : entriesEach = 536870928 := rfl
    simp only [Nat.succ_mul] at p room
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_left (by scalar_tac)] at run
    dsimp only at run
    split at run
    · have less : (core.num.Usize.saturating_sub j 1#usize).val = d := by
        rw [RustM3.sub_val]
        simp [size]
      simp only [lift,bind_ok,fetch,deref_val] at run
      have at_ : (core.num.Usize.saturating_sub j 1#usize).val < order.val.length := by omega
      have read := List.getElem?_eq_getElem at_
      rw [read] at run
      generalize order.val[(core.num.Usize.saturating_sub j 1#usize).val] = n at read run
      have here := all n (List.mem_of_getElem? read)
      dsimp only at run
      obtain ⟨⟨t1,g1,m1,mt1⟩,step,run⟩ := returned run
      obtain ⟨_,step',note1,p1,move1⟩ := finishes (occurrence_runs (i := i + d * nodesEach)
        (r := r + d * rowsEach) (c := c + d) (z := z) loose q lists choose base same
        (p.weaken (by omega) (by omega) (by omega)) note titled mine low here (by omega) fit mt)
      cases Result.ok_injective (step'.symm.trans step)
      have final1 := occurred final (chosen n (List.mem_of_getElem? read)) step
        (grows_of move1.under) move1.bodies
      simp only [uncurry_apply_pair] at run
      dsimp only at note1 p1 move1 final1
      split at run
      · exact ih _ {t1 with stopped := some (id,some (core.num.Usize.saturating_sub j 1#usize))} g1
          m1 mt1 (z + 536870928) out less (by omega) (move1.patterns.trans same) p1
          ⟨note1.lifted,note1.ordinary,note1.arranged,note1.calls,note1.applications,
            note1.issues,note1.omissions⟩ (titled.move move1) (by omega) final1 run
      · exact ih _ _ g1 m1 mt1 (z + 536870928) out less (by omega) (move1.patterns.trans same) p1
          note1 (titled.move move1) (by omega) final1 run
    · cases Result.ok_injective run
      exact final

/-- Rewriting the selected rows of one body keeps the open rows final. -/
theorem selected (loose : Loose Q) (q : Reaches h sc used) (lists : Readable h)
    (choose : Elected h s) (base : Inside h) (mine : used id) (low : id.val < h.bodies.val.length)
    (fit : 72057594306363392 ≤ Usize.max) {l : scope.Level}
    (read : sc.levels.val[id.val]? = some l)
    {v : alloc.vec.Vec graph.Node} (row : s.system.rows.val[id.val]? = some v)
    (chosen : ∀ n ∈ v.val, K n) (same : g.patterns = h.patterns)
    (p : State Q h x y m g (i + v.val.length * nodesEach)
      (r + v.val.length * rowsEach + 2 * (turns id id l.written.val + 1)) (c + v.val.length))
    (note : Noted g w z) (titled : Titled m g)
    (room : z + 268435456 + v.val.length * entriesEach ≤ Usize.max) (mt : budget.Meter)
    (final : Final b sc T D K m g) {out}
    (run : rewrite.Rewrites.body w g m sc s id mt = .ok out) :
    Final b sc T D K out.2.2.1 out.2.1 := by
  unfold rewrite.Rewrites.body at run
  obtain ⟨⟨t1,g1,mt1⟩,put,run⟩ := returned run
  obtain ⟨_,put',note1,p1,move1⟩ := finishes (install_runs (id := id)
    ⟨lists,same,p.under.stable.names⟩ choose p note low (by omega) mt)
  cases Result.ok_injective (put'.symm.trans put)
  dsimp only at note1 p1 move1
  simp only [uncurry_apply_pair,fetch,deref_val,bind_ok] at run
  rw [row] at run
  dsimp only at run
  have titled1 : Titled m g1 :=
    ⟨titled.aligned,fun n hit => move1.under.written (titled.written n hit)⟩
  have final1 := final.move (.refl K m) (grows_of move1.under) (installed put)
  obtain ⟨w1,mark,run⟩ := returned run
  have known : Noted g1 w1 (z + 268435456) := by
    split at mark
    · cases Result.ok_injective mark
      exact ⟨note1.lifted,note1.ordinary,note1.arranged,note1.calls,note1.applications,
        note1.issues,note1.omissions⟩
    · cases Result.ok_injective mark
      exact note1
  obtain ⟨⟨t2,g2,m2,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩,loop,run⟩ := returned run
  have final2 := kept_rows (i := i) (r := r + 2 * (turns id id l.written.val + 1)) (c := c) loose q
    lists choose base mine low fit v (choose.nodes v (List.mem_of_getElem? row)) chosen v.val.length
    (alloc.vec.Vec.len v) w1 g1 m mt1 (z + 268435456) _ (by simp) le_rfl
    (move1.patterns.trans same) (p1.weaken (by omega) (by omega) (by omega)) known titled1 room
    final1 loop
  simp only [uncurry_apply_pair] at run
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok] at run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := finishes (iter_runs l.written)
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨g3,walk,run⟩ := returned run
  have final3 := holders l.written.val it g2 id _ pending final2 walk
  obtain ⟨g4,put4,run⟩ := returned run
  cases Result.ok_injective run
  exact publish final3 put4

end

end RustM4.Configured.SourceLocating
