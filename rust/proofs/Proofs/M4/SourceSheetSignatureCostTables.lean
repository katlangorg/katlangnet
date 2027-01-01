import Proofs.M4.SourceSheetSignatureCostTrace
import Proofs.M4.SourceSheetSignatureCostInputs
import Proofs.M4.SourceSheetResolutionDetector

/-! Graph tables during detection. Rebuilding an expression only appends.
Publishing a row preserves definition kind and assignment, and installing
an inferred head uses at most one pattern per input. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.SourceLocating (before)
open Configured.SourceSealing (push_ran)

variable {o : Opening} {g h j : graph.Graph} {i : graph.Instance}
  {m : overlay.Map} {n : Nat}

def Short (n : Nat) (g : graph.Graph) (id : graph.Patterns) :=
  ∃ ps, g.patterns.val[id.val]? = some ps ∧ ps.val.length ≤ n

structure Along (n : Nat) (g h : graph.Graph) : Prop where
  nodes : g.nodes.val <+: h.nodes.val
  rows : g.rows.val <+: h.rows.val
  bodies : ∀ i : graph.Instance, ∀ a, g.bodies.val[i.val]? = some a →
    ∃ b, h.bodies.val[i.val]? = some b ∧ b.kind = a.kind ∧ b.assignment = a.assignment ∧
      (i = 0#usize → Short n g a.parameters → Short n h b.parameters)

theorem Along.refl (n g) : Along n g g :=
  ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ read => ⟨_,read,rfl,rfl,fun _ h => h⟩⟩

theorem Along.trans (x : Along n g h) (y : Along n h j) : Along n g j := by
  refine ⟨x.nodes.trans y.nodes,x.rows.trans y.rows,fun i a get => ?_⟩
  obtain ⟨_,read,kind,assign,few⟩ := x.bodies _ _ get
  obtain ⟨_,hit,form,whole,small⟩ := y.bodies _ _ read
  exact ⟨_,hit,form.trans kind,whole.trans assign,fun z t => small z (few z t)⟩

theorem Along.expr (x : Along n g h) {z e} (get : graph.Graph.expr g z = .ok e) :
    graph.Graph.expr h z = .ok e := (Admit.expr_iff ..).mpr
  (before x.nodes ((Admit.expr_iff ..).mp get))

theorem Along.items (x : Along n g h) {r xs}
    (get : graph.Graph.bundle_items g r = .ok xs) : graph.Graph.bundle_items h r = .ok xs := by
  simp only [graph.Graph.bundle_items,fetch,deref_val,bind_ok] at get ⊢
  cases at_ : g.rows.val[r.val]? with
  | none => simp [at_] at get
  | some _ => rw [before x.rows at_]; rwa [at_] at get

theorem Term.later {z r} (term : Term g z r) (x : Along n g h) : Term h z r := by
  induction term with
  | empty get eq => exact .empty (x.expr get) eq
  | bool get eq => exact .bool (x.expr get) eq
  | param get eq => exact .param (x.expr get) eq
  | read get eq => exact .read (x.expr get) eq
  | call get eq _ args _ fn each => exact .call (x.expr get) eq fn (x.items args) each
  | spread get eq _ ih => exact .spread (x.expr get) eq ih

private theorem update {a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (v : graph.Algorithm) (kind : v.kind = a.kind) (whole : v.assignment = a.assignment)
    (short : i = 0#usize → Short n g a.parameters → Short n g v.parameters) :
    Along n g (back v) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  refine ⟨List.prefix_rfl,List.prefix_rfl,fun j b get => ?_⟩
  have shape : (Lowering.put g i v).bodies.val = g.bodies.val.set i.val v :=
    RustM3.write_val _ _ _
  rw [shape]
  by_cases same : i.val = j.val
  · cases UScalar.eq_of_val_eq same
    cases Option.some.inj (read.symm.trans get)
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
    exact ⟨v,rfl,kind,whole,short⟩
  rw [List.getElem?_set_ne same]
  exact ⟨_,get,rfl,rfl,fun _ h => h⟩

theorem addRow {vs k} (run : graph.Graph.bundle g vs = .ok (k,h)) (n) :
    Along n g h ∧ graph.Graph.bundle_items h k = .ok (alloc.vec.Vec.deref vs) := by
  rw [graph.Graph.bundle] at run
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨⟨List.prefix_rfl,⟨[vs],(push_ran put).symm⟩,
    fun _ _ read => ⟨_,read,rfl,rfl,fun _ h => h⟩⟩,?_⟩
  simp [graph.Graph.bundle_items,fetch,push_ran put]

private theorem bundle {r k} (run : overlay.Map.bundle m g r = .ok (k,h)) (n) :
    Along n g h := by
  rw [overlay.Map.bundle] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run; exact .refl _ _
  exact (addRow run n).1

private theorem publish (run : overlay.Map.publish m g i = .ok h) (n) : Along n g h := by
  rw [overlay.Map.publish] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,first,run⟩ := returned run
  obtain ⟨⟨_,_⟩,second,run⟩ := returned run
  obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  exact (bundle first n).trans ((bundle second n).trans (update edit _ rfl rfl (fun _ x => x)))

private theorem rows {it xs j k} (rest : Rest it xs)
    (run : overlay.Map.level_loop1 it m g i j = .ok (h,k)) (n) : Along n g h ∧ i = k := by
  induction xs generalizing it g j with
  | nil =>
    rw [overlay.Map.level_loop1,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl _ _,rfl⟩
  | cons row xs ih =>
    obtain ⟨_,go,tail⟩ := RustM2.more rest
    rw [overlay.Map.level_loop1,go,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · obtain ⟨_,step,run⟩ := returned run
        obtain ⟨more,eq⟩ := ih tail run
        exact ⟨(publish step n).trans more,eq⟩
      exact ih tail run
    exact ih tail run

private theorem patterns {it xs v w s} (rest : Rest it xs)
    (run : overlay.Map.level_loop2 it s i v = .ok w) :
    w.val.length ≤ v.val.length + xs.length := by
  induction xs generalizing it v with
  | nil =>
    rw [overlay.Map.level_loop2,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    simp
  | cons x xs ih =>
    obtain ⟨_,go,tail⟩ := RustM2.more rest
    rw [overlay.Map.level_loop2,go,bind_ok] at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact (ih tail run).trans (by simp)
    | some _ =>
      obtain ⟨_,put,run⟩ := returned run
      exact (ih tail run).trans (by simp [push_ran put]; omega)

private theorem installed {ps id b back} (call : graph.Graph.signature g ps = .ok (id,h))
    (edit : graph.Graph.edit h i = .ok (b,back))
    (bound : i = 0#usize → ps.val.length ≤ n) :
    Along n g (back {b with parameters := id}) := by
  obtain ⟨v,same,loc,table,pairs⟩ := Host.Shape.signed call
  have shape : Along n g h := by
    conv => rhs; rw [same]
    refine ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ read => ⟨_,read,rfl,rfl,?_⟩⟩
    rintro _ ⟨_,get,low⟩
    exact ⟨_,before (show g.patterns.val <+: h.patterns.val from ⟨[v],table.symm⟩) get,low⟩
  apply shape.trans
  apply update edit {b with parameters := id} rfl rfl
  intro root _
  refine ⟨v,?_,by rw [←pairs.length_eq]; exact bound root⟩
  change h.patterns.val[id.val]? = _
  rw [table,loc,List.getElem?_concat_length]

theorem levelTail {a : Settled o} {u} (room : Share o a.a 2)
    (run : overlay.Map.level m g a.f a.u i = .ok (u,h)) :
    ∃ l k, scope.Scopes.level a.u i = .ok l ∧
      overlay.Map.level_loop0 m g a.f a.u l.occurrences (alloc.vec.Vec.len l.occurrences) =
        .ok (u,k) ∧ Along (size o) k h := by
  rw [overlay.Map.level] at run
  obtain ⟨l,get,run⟩ := returned run
  obtain ⟨⟨p,k⟩,loop,run⟩ := returned run
  obtain ⟨_,iter,run⟩ := returned run
  cases Result.ok_injective iter
  obtain ⟨⟨v,j⟩,order,run⟩ := returned run
  obtain ⟨part,eq⟩ := rows (rest_start _) order (size o)
  subst j
  obtain ⟨w,step,run⟩ := returned run
  have kept := part.trans (publish step _)
  obtain ⟨y,read,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  cases b
  · obtain ⟨_,start,run⟩ := returned run
    cases Result.ok_injective start
    obtain ⟨ps,walk,run⟩ := returned run
    obtain ⟨⟨id,z⟩,put,run⟩ := returned run
    obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨l,k,get,loop,kept.trans (installed put edit ?_)⟩
    intro root
    subst i
    have low := patterns (rest_start _) walk
    simpa using low.trans (by simpa using (inputs a room).2 y read :
      (alloc.vec.Vec.new graph.Pattern).val.length +
        (alloc.vec.Vec.deref y.inputs).val.length ≤ size o)
  cases Result.ok_injective run
  exact ⟨l,k,get,loop,kept⟩

theorem heads (o : Opening) (h : Along (size o) o.l.program g) :
    ∃ own, Heads o g own ∧ Width g own (size o) := by
  have whole : o.x.assignment = none := by
    have shape := SourceSheetAnswers.scene o
    generalize o.c = c, o.p.worksheet = w at shape
    cases shape with
    | literal _ main _ _ | call _ main _ => exact main.whole
  obtain ⟨x,hit,kind,closed,few⟩ := h.bodies _ _ (SourceSheetAnswers.way o).body
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨v,blank,nil⟩ := load.blank
  have short : Short (size o) o.l.program o.x.parameters := by
    rw [(SourceSheetAnswers.way o).head]
    exact ⟨v,blank,by simp [nil]⟩
  obtain ⟨ps,get,low⟩ := few rfl short
  refine ⟨x.parameters,⟨⟨x,(Admit.body_iff ..).mpr hit,
    kind.trans (SourceSheetAnswers.way o).kind,closed.trans whole,rfl⟩,?_⟩,?_⟩
  · intro d eq
    obtain ⟨_,cl⟩ := SourceSheetAnswers.clause eq
    obtain ⟨y,read,form,_⟩ := h.bodies _ _ cl.body
    exact ⟨y,(Admit.body_iff ..).mpr read,form.trans cl.proc.kind⟩
  intro xs read
  simp [graph.Graph.items,fetch,get] at read
  subst xs
  simpa using low

end RustM4.Sheet.SourceSheetSignatureCost
