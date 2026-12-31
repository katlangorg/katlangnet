import Proofs.M4.SourceScheduledChecksRefused

/-! The open targets of a body. A target with a name or a block at its head
charges at most two trails. Every other one is refused and read by name. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n k : Nat}

/-- An open target of the final program. Its depth is bounded, and a head
that stands in the text is written. -/
structure Aim (p g : graph.Graph) (map : overlay.Map) (x : graph.Node) : Prop where
  deep : Deep g 1024 x
  written : ∀ m q raw, Heads g x m → map.places.val[m.val]? = some q →
    q.origin = .Written raw → Written p raw

private theorem head_steps (h : Nat) : ∀ {x : graph.Node}, Deep g h x →
    exposure.paths.Flow.opens_loop0_loop0 g x ⦃ y => Heads g x y ∧ Deep g h y ⦄ := by
  induction h with
  | zero => intro x d; cases d
  | succ h ih =>
    intro x d
    rw [exposure.paths.Flow.opens_loop0_loop0.eq_def]
    go stored_runs d.low as e read
    cases eq : e.term
    case Dot r q o a b =>
      cases a with
      | some a => exact returns rfl ⟨.here x,d⟩
      | none =>
        obtain ⟨l,same,down⟩ := d.receiver read eq
        cases Nat.succ.inj same
        dsimp only
        obtain ⟨y,run,up,ok⟩ := finishes (ih down)
        exact returns run ⟨.next read eq up,ok.weaken (Nat.le_succ _)⟩
    all_goals exact returns rfl ⟨.here x,d⟩

private theorem Mapped.opens_loop (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (xs : List graph.Node) :
    ∀ {it : core.slice.iter.Iter graph.Node} {F : Access.Flow} {n : Nat}, Rest it xs →
      (∀ x ∈ xs, Aim p g map x) → Grows g s paths c F n → n + 4 * xs.length < Usize.max →
        exposure.paths.Flow.opens_loop0 it F g s f map i
          ⦃ t => After g s paths c F (n + 4 * xs.length) t ⦄ := by
  induction xs with
  | nil =>
    intro it F n tail _ v _
    rw [exposure.paths.Flow.opens_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F n tail all v room
    obtain ⟨jt,get,rest⟩ := more tail
    simp only [List.length_cons] at room ⊢
    rw [exposure.paths.Flow.opens_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    have aim := all x List.mem_cons_self
    have again {T : Access.Flow} (a : After g s paths c F (n+4) T) :
        exposure.paths.Flow.opens_loop0 jt T g s f map i
          ⦃ t => After g s paths c F (n + 4 * (xs.length + 1)) t ⦄ := by
      obtain ⟨t,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem x hit))
        a.flow (by omega))
      exact returns run ((a.then last).weaken (by omega))
    have stay := again (v.weaken (Nat.le_add_right n 4)).still
    go head_steps 1024 aim.deep as y ⟨up,deep⟩
    go stored_runs deep.low as e _
    refine via (fun _ => True) (by quick) fun b _ => ?_
    split
    · go h.source_runs deep.low as o found
      cases o with
      | none => exact stay
      | some raw =>
        obtain ⟨_,q,place,origin⟩ := found raw rfl
        dsimp only
        go h.toView.open_runs (aim.written y q raw up place origin) as r _
        refine via (fun _ => True) (by quick) fun d _ => ?_
        split
        · go h.place_runs v site as w ⟨one,_,_⟩
          go h.trail_runs v (by omega) site (j := w.consult) one aim.deep.low .Open as t good
          have fine := again (good.weaken (show n + 2 ≤ n + 4 by omega))
          cases (y != x) with
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte]
            exact fine
          | true =>
            simp only [↓reduceIte,bind_ok]
            refine via (fun _ => True) (by quick) fun d _ => ?_
            split
            · go h.trail_runs good.flow (by omega) site (j := i)
                ((h.count ▸ site : i.val < g.bodies.val.length).trans_le good.flow.slots)
                aim.deep.low .Open as u more
              exact again (good.then more)
            · exact fine
        · exact stay
    · go h.refused_runs thin v (by omega) space site aim.deep as t good
      exact again (good.weaken (Nat.le_add_right n 4))

/-- The targets of a body add at most four entries each. -/
theorem Mapped.opens_runs (h : Mapped p g s f map) (thin : Narrow g k)
    (space : (k + 2) * c + 1 ≤ Usize.max) (v : Grows g s paths c F n)
    (room : n + 4 * k < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    (aims : ∀ a ys, g.bodies.val[i.val]? = some a → g.rows.val[a.opens.val]? = some ys →
      ∀ x ∈ ys.val, Aim p g map x) :
    exposure.paths.Flow.opens F g s f map i ⦃ t => After g s paths c F (n + 4 * k) t ⦄ := by
  unfold exposure.paths.Flow.opens
  go h.body site as a ⟨here,low⟩
  obtain ⟨ys,read,long,_⟩ := h.toView.row_read thin low.1
  go SourceScheduledChecks.bundle_runs low.1 as xs ⟨r,read',eq⟩
  cases Option.some.inj (read.symm.trans read')
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  obtain ⟨t,run,last⟩ := finishes (h.opens_loop thin space site ys.val (it := ⟨xs,0⟩)
    (by simp [Rest,eq]) (aims a ys here read) v (by omega))
  exact returns run (last.weaken (by omega))

end RustM4.Configured.SourceScheduledChecks
