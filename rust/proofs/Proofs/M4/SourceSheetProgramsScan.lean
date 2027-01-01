import Proofs.M4.SourceSheetProgramsTame
import Proofs.M4.Priority

/-! The scan for missing modules reads the scene and reports nothing. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {k : graph.Name} {n : graph.Node} {B : graph.Instance → Prop}

private theorem row_iff (g : graph.Graph) (i : graph.Rows) (s : Slice graph.Node) :
    graph.Graph.bundle_items g i = .ok s ↔ Bundle g i s.val := by
  simp only [graph.Graph.bundle_items,fetch,deref_val,bind_ok,Bundle]
  cases get : g.rows.val[i.val]? with
  | none => simp
  | some v =>
    simp only [Result.ok.injEq,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨v,rfl,by simp⟩
    · rintro ⟨_,rfl,eq⟩
      apply Slice.ext
      simpa using eq

private theorem row_same {i : graph.Rows} {xs ys} (a : Bundle g i xs) (b : Bundle g i ys) : xs = ys := by
  obtain ⟨v,get,rfl⟩ := a
  obtain ⟨u,read,rfl⟩ := b
  rw [Option.some.inj (get.symm.trans read)]

/-- A child that the shared walk reads under a tame node is tame. -/
theorem Tame.child {e i v pos} (x : Tame g k n) (read : graph.Graph.expr g n = .ok e)
    (run : walk.child g e.term i = .ok (some (v,pos))) : Tame g k v := by
  have get := (Admit.expr_iff ..).mp read
  have item : ∀ (r : graph.Rows) ns (j : Usize) p, Bundle g r ns → (∀ m ∈ ns, Tame g k m) →
      walk.at g r j p = .ok (some (v,pos)) → Tame g k v := by
    intro r ns j p rows each run
    rw [walk.at] at run
    obtain ⟨s,items,run⟩ := returned run
    have eq := row_same ((row_iff ..).mp items) rows
    obtain ⟨o,at_,run⟩ := returned run
    rw [fetch] at at_
    have at_ := Result.ok_injective at_
    cases o with
    | none => simp at run
    | some m =>
      simp only [Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
      exact each v (by rw [←eq,←run.1]; exact List.mem_of_getElem? at_)
  cases x with
  | leaf at_ flat =>
    cases Option.some.inj (get.symm.trans at_)
    generalize e.term = t at run flat
    cases flat <;> simp [walk.child] at run
  | call at_ eq callee rows each =>
    cases Option.some.inj (get.symm.trans at_)
    rw [eq,walk.child] at run
    split at run
    · simp only [Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
      exact run.1 ▸ callee.tame
    obtain ⟨j,_,run⟩ := returned run
    exact item _ _ j _ rows each run
  | spread at_ eq tail =>
    cases Option.some.inj (get.symm.trans at_)
    rw [eq,walk.child,walk.unary] at run
    split at run
    · simp only [Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
      exact run.1 ▸ tail
    simp at run

inductive Visiting (g : graph.Graph) (k : graph.Name) (B : graph.Instance → Prop) :
    modules.Visit → Prop where
  | body {i} : B i → Visiting g k B (.Body i)
  | expression {m : graph.Node} : Tame g k m → Visiting g k B (.Expression m)
  | children {m : graph.Node} {i} : Tame g k m → Visiting g k B (.Children m i)
  | bundle {r i ns} : Bundle g r ns → (∀ m ∈ ns, Tame g k m) → Visiting g k B (.Bundle r i)
  | properties {b i} : B b → Visiting g k B (.Properties b i)
  | arms {b i} : B b → Visiting g k B (.Arms b i)

private theorem body {c u : modules.Walk} {i} (calm : Calm g k B) (held : Held (Visiting g k B) c.work)
    (hit : B i) (run : modules.Walk.body c g i = .ok u) : Held (Visiting g k B) u.work := by
  rw [modules.Walk.body] at run
  obtain ⟨⟨s,back⟩,_,run⟩ := returned run
  obtain ⟨⟨b,s1⟩,_,run⟩ := returned run
  dsimp only at run
  cases b with
  | false => cases Result.ok_injective run; exact held
  | true =>
    simp only [uncurry_apply_pair,↓reduceIte] at run
    obtain ⟨x,read,run⟩ := returned run
    obtain ⟨y,get,pending,kind,opens,⟨ns,out,each⟩,_⟩ := calm i hit
    cases Option.some.inj (((Admit.body_iff ..).mp read).symm.trans get)
    simp only [pending,Bool.false_eq_true,↓reduceIte] at run
    rcases kind with kind|kind <;>
      simp only [kind,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at run
    all_goals
      obtain ⟨p,first,run⟩ := returned run
      obtain ⟨p1,second,first⟩ := returned first
      obtain ⟨p2,third,run⟩ := returned run
      cases Result.ok_injective run
      exact ((held.push (.bundle out each) second).push (.properties hit) first).push
        (.bundle opens (by simp)) third

theorem scan_step {c u : modules.Walk} {x o} (calm : Calm g k B)
    (held : Held (Visiting g k B) c.work) (safe : Visiting g k B x)
    (run : modules.Walk.step c g x = .ok (o,u)) :
    (∀ n, o = some n → Tame g k n) ∧ Held (Visiting g k B) u.work := by
  cases safe with
  | body hit =>
    rw [modules.Walk.step] at run
    obtain ⟨_,call,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨by simp,body calm held hit call⟩
  | @expression n tame =>
    rw [modules.Walk.step] at run
    obtain ⟨⟨s,back⟩,_,run⟩ := returned run
    obtain ⟨⟨b,s1⟩,_,run⟩ := returned run
    dsimp only at run
    cases b with
    | false => cases Result.ok_injective run; exact ⟨by simp,held⟩
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte] at run
      obtain ⟨e,read,run⟩ := returned run
      have get := (Admit.expr_iff ..).mp read
      have go : ∀ (q : Result (Option graph.Node × modules.Walk)),
          (∃ v, q = (do
            let p ← walk.Pending.push c.work (modules.Visit.Children n 0#usize)
            .ok (some n,{c with work := p, nodes := v}))) → q = .ok (o,u) →
          (∀ n, o = some n → Tame g k n) ∧ Held (Visiting g k B) u.work := by
        rintro _ ⟨v,rfl⟩ run
        obtain ⟨p,push,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨by rintro _ ⟨⟩; exact tame,held.push (.children tame) push⟩
      have tame' := tame
      cases tame with
      | leaf at_ flat =>
        cases Option.some.inj (get.symm.trans at_)
        generalize e.term = t at run flat
        cases flat <;> exact go _ ⟨_,rfl⟩ run
      | call at_ eq _ _ _ =>
        cases Option.some.inj (get.symm.trans at_)
        rw [eq] at run
        exact go _ ⟨_,rfl⟩ run
      | spread at_ eq _ =>
        cases Option.some.inj (get.symm.trans at_)
        rw [eq] at run
        exact go _ ⟨_,rfl⟩ run
  | children tame =>
    rw [modules.Walk.step] at run
    obtain ⟨e,read,run⟩ := returned run
    obtain ⟨q,at_,run⟩ := returned run
    rcases q with _|⟨v,pos⟩
    · cases Result.ok_injective run; exact ⟨by simp,held⟩
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,first,run⟩ := returned run
    obtain ⟨_,second,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨by simp,(held.push (.children tame) first).push (.expression (tame.child read at_)) second⟩
  | bundle rows each =>
    rw [modules.Walk.step] at run
    obtain ⟨s,items,run⟩ := returned run
    obtain ⟨q,at_,run⟩ := returned run
    have eq := row_same ((row_iff ..).mp items) rows
    rw [fetch] at at_
    have at_ := Result.ok_injective at_
    cases q with
    | none => cases Result.ok_injective run; exact ⟨by simp,held⟩
    | some v =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,first,run⟩ := returned run
      obtain ⟨_,second,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨by simp,(held.push (.bundle rows each) first).push
        (.expression (each v (eq ▸ List.mem_of_getElem? at_))) second⟩
  | @properties b i hit =>
    rw [modules.Walk.step] at run
    obtain ⟨a,read,run⟩ := returned run
    obtain ⟨q,at_,run⟩ := returned run
    obtain ⟨y,get,_,_,_,_,members,_⟩ := calm b hit
    cases Option.some.inj (((Admit.body_iff ..).mp read).symm.trans get)
    rw [fetch] at at_
    have at_ := Result.ok_injective at_
    cases q with
    | none => cases Result.ok_injective run; exact ⟨by simp,held⟩
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,first,run⟩ := returned run
      obtain ⟨p,prop,run⟩ := returned run
      obtain ⟨_,second,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨p',found,inside⟩ := members m (by simpa using List.mem_of_getElem? at_)
      cases Option.some.inj (((Admit.property_iff ..).mp prop).symm.trans found)
      exact ⟨by simp,(held.push (.properties hit) first).push (.body inside) second⟩
  | @arms b i hit =>
    rw [modules.Walk.step] at run
    obtain ⟨a,read,run⟩ := returned run
    obtain ⟨q,at_,run⟩ := returned run
    obtain ⟨y,get,_,_,_,_,_,arms⟩ := calm b hit
    cases Option.some.inj (((Admit.body_iff ..).mp read).symm.trans get)
    rw [fetch] at at_
    have at_ := Result.ok_injective at_
    cases q with
    | none => cases Result.ok_injective run; exact ⟨by simp,held⟩
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,first,run⟩ := returned run
      obtain ⟨_,second,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨by simp,(held.push (.arms hit) first).push
        (.body (arms m (by simpa using List.mem_of_getElem? at_))) second⟩

end RustM4.Sheet.SourceSheetPrograms
