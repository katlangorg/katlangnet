import Proofs.M4.SourceKeepingBodies
import Proofs.M4.SourceKeepingStages
import Proofs.M4.SourceLocatingFree
import Proofs.M4.SourceRecordingCarried

/-! The open rows of a resolved program. The detection copies an open target below the same written
expressions. The selection keeps only rows that stay inside the free expressions, so the metered
rewrite does not touch the open rows. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root
open SourceRecording (Shut Pass Longer Sited Kept Row Step)
open SourceLocating (Steady Drift Final Lasting Opened Top Out Drawn before)
open SourceReplaying (Assured RowRoom source_choice_elects source_choice_rows)
open SourceScheduledChecks (Heads)

variable {S K T : graph.Node → Prop} {N D : Nat} {b g g0 h : graph.Graph} {s : scope.Scopes}
  {m u : overlay.Map} {n : graph.Node} {i : graph.Instance} {e f : rewrite.Rewrites}
  {x y : budget.Meter} {sc : scope.Scopes} {c : signature.Selection} {Q : graph.Patterns → Prop}

/-- Tables that only get longer and keep their names grow. -/
private theorem grown (long : Longer g h) (frame : Access.Placement.Frame g h) :
    SourceSettling.Grows g h := by
  refine ⟨long.nodes,List.prefix_iff_getElem?.mpr fun i low => ?_,long.links,frame.names,
    frame.toStable.fixed.length⟩
  exact long.rows i _ not_false (List.getElem?_eq_getElem low)

/-- An occurrence of `K` changes no entry of an open row. -/
private theorem occurred {z} (fit : Final b s T D K m g) (here : K n)
    (run : katlang_kernel.rewrite.Rewrites.occurrence e g m sc c (i,n) z = .ok (f,h,u,y))
    (grow : SourceSettling.Grows g h) (bodies : h.bodies = g.bodies) : Final b s T D K u h := by
  obtain ⟨w,o,kept,put⟩ := Keeping.occurrence run
  obtain ⟨q,old,write⟩ := SourceLocating.replaced_entry put
  change u.places.val = _ at write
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

/-- A new parameter list leaves the open rows alone. -/
private theorem installed (run : katlang_kernel.rewrite.Rewrites.install e g c i x = .ok (f,h,y)) :
    Lasting g h := by
  have stay : Lasting g g := fun _ x read => ⟨x,read,rfl⟩
  have change {a back ps} (edit : graph.Graph.edit g i = .ok (a,back)) :
      Lasting g (back {a with parameters := ps}) := by
    obtain ⟨read,write⟩ := SourceRecording.edited edit
    obtain ⟨v,eq,bodies⟩ := write {a with parameters := ps}
    rw [eq]
    intro j y here
    change ∃ z, v.val[j]? = some z ∧ _
    rw [bodies]
    by_cases same : i.val = j
    · subst same
      cases Option.some.inj (read.symm.trans here)
      exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,rfl⟩
    exact ⟨y,by rw [List.getElem?_set_ne same]; exact here,rfl⟩
  unfold katlang_kernel.rewrite.Rewrites.install at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact stay
  | some k =>
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact stay
    | some plan =>
      dsimp only at run
      obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        cases Result.ok_injective run
        exact change edit
      cases Result.ok_injective run
      exact change edit

/-- Every step of a metered rewrite keeps the entries of the open rows final. -/
private theorem finals {fs : «structure».Facts} (plans : ∀ x ∈ c.plans.val, Q x.parameters) :
    Carries (fun n => n.val < N ∧ K n) sc fs c
      (fun e g m _ => Passing S N Q g0 e g m ∧ Final b s T D K m g) where
  occurrence := fun ⟨⟨T,K⟩,fit⟩ ⟨low,here⟩ call => by
    obtain ⟨T1,K1⟩ := made_occurrence T.placed K low call
    exact ⟨⟨T.step T1,K1⟩,occurred fit here call (grown T1.longer (Framed.occurrence call)) T1.bodies⟩
  stopped := fun _ ⟨⟨T,K⟩,fit⟩ => ⟨⟨T,K.same rfl rfl⟩,fit⟩
  spend := fun state _ => state
  install := fun ⟨⟨T,K⟩,fit⟩ call => by
    obtain ⟨next,G⟩ := pass_install T K plans call
    exact ⟨next,fit.move (.refl _ _) (grown G (Framed.install call)) (installed call)⟩
  publish := fun ⟨⟨T,K⟩,fit⟩ call => by
    obtain ⟨T1,G⟩ := T.publish call
    obtain ⟨grow,_,opened⟩ := SourceLocating.published fit.tops fit.opened call
    exact ⟨⟨T1,K.grow G.any⟩,fit.apart,fit.own,
      fun n z mem out => (fit.tops n z mem out).later (.refl _) grow,opened⟩
  turn := fun ⟨⟨T,K⟩,fit⟩ call => by
    obtain ⟨T1,G⟩ := pass_alias T call
    exact ⟨⟨T1,K.grow G.any⟩,fit.move (.refl _ _)
      (grown G (Access.Placement.Keep.aliasBody _ _ _ _ _ _ call)) (SourceLocating.aliased call)⟩

/-- Every head below a copy has its source in the set of that copy. -/
private theorem heads_drawn {R : graph.Node → Prop} {n o : graph.Node} (heads : Heads g n o) :
    ∀ d, Drawn m g R d n →
      ∃ p, m.places.val[o.val]? = some p ∧ ∀ q, p.origin = .Written q → R q := by
  induction heads with
  | here n =>
    intro d drawn
    cases drawn with
    | intro _ _ place origin _ => exact ⟨_,place,origin⟩
  | next read dot _ ih =>
    intro d drawn
    cases drawn with
    | intro read' parts _ _ next =>
      cases Option.some.inj (read.symm.trans read')
      rw [dot] at parts
      cases Option.some.inj parts
      exact ih _ (next _ List.mem_cons_self)

/-- A rewrite that keeps track of no written expression starts at the places of the selection. -/
theorem Reached.unplaced {l : Loaded} {a b : Analysis} {k m g t h c n e o}
    (R : Reached l a b k m g t h c n e o) : Sited (fun _ => False) h.nodes.val.length Shut h t ∧
      Row (fun _ => False) h.nodes.val.length Shut h 0#usize := by
  have settled := R.chosen.toSettled
  refine ⟨⟨le_rfl,nofun,nofun,fun n p read => ⟨nofun,fun high => by
    have := (List.getElem?_eq_some_iff.mp read).choose
    have nodes : h.nodes = g.nodes := by rw [R.more.program]
    rw [R.found.places,← nodes] at this
    omega⟩⟩,?_⟩
  obtain ⟨old,start⟩ := settled.start
  obtain ⟨⟨v,at_,empty⟩,_⟩ := SourceRecording.loaded_empty settled.input
  rw [← (SourceScheduledSettlement.opened start).1] at at_
  have wrote : h.rows = g.rows := by rw [R.more.program]
  exact ⟨not_false,v,by rw [wrote]; exact before R.found.rows at_,by rw [empty]; nofun⟩

/-- **The open rows of a resolved program stay shallow, and their written expressions stay in their
tables.** -/
theorem source_kept_targets (q : Assured) (rows : RowRoom) {l : Loaded} {a b : Analysis}
    (state : Stood l a b) : ∀ i ∈ b.scopes.order.val, ∀ x v,
      b.program.bodies.val[i.val]? = some x → b.program.rows.val[x.opens.val]? = some v →
        ∀ n ∈ v.val, SourceScheduledChecks.Deep b.program 1024 n ∧
          ∀ m q raw, Heads b.program n m → b.map.places.val[m.val]? = some q →
            q.origin = .Written raw → SourceScheduledSettlement.Written a.program raw := by
  obtain ⟨k,m,g,t,h,c,n,e,o,R⟩ := reached q rows state
  have settled := R.chosen.toSettled
  have bodies : h.bodies = g.bodies := by rw [R.more.program]
  have joined : SourceSettling.Grows g h := by
    rw [R.more.program]
    exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl,rfl⟩
  have placed := (SourceLocating.settled_parted settled).placed
  obtain ⟨held,opened⟩ := SourceLocating.mapped_holds q.narrow q.few R.chosen.toMapped R.fine
  obtain ⟨_,planted⟩ := SourceLocating.source_free_rows q.narrow q.few R.chosen.toMapped R.fine
  obtain ⟨_,furnished⟩ := SourceLocating.source_free_bodies q.narrow q.few R.chosen.toMapped R.fine
  have own := fun n aim => held.own n
    (SourceLocating.settled_deep settled n (placed n aim)).low
  have tops := fun n z aim out => (held.tops n z aim out).later (Steady.refl _) joined
  have opened := opened.later joined bodies fun z top => top.later (Steady.refl _) joined
  obtain ⟨sited,blank⟩ := R.unplaced
  have final : Opened a.program b.scopes (SourceLocating.Targeted a.program b.scopes) 600 b.map
      b.program := by
    by_cases done : c.finished = true
    · exact ((finals (K := fun z => ∃ v ∈ c.system.rows.val, z ∈ v.val) (Q := fun _ => True)
        (S := fun _ => False) (N := h.nodes.val.length) (g0 := h) (fun _ _ => trivial)).applied
          (fun _ ⟨⟨T,K⟩,fit⟩ => ⟨⟨T,K.same rfl rfl⟩,fit⟩)
          (fun _ v hit n mem => ⟨((source_choice_elects q).elected _ _ _ _ _ _ _ _ _ _ _ R.chosen
            done).nodes v hit n mem,v,hit,mem⟩)
          (fun e new => ⟨⟨.start sited blank,blank_kept new⟩,fun z ⟨v,hit,mem⟩ => by
            obtain ⟨_,tree⟩ := source_choice_rows q R.chosen R.fine done
              (SourceLocating.source_free_world q.narrow q.few R.chosen.toMapped R.fine) planted
              furnished (by scalar_tac) v hit z mem
            obtain ⟨_,p,place,origin⟩ := tree.kept
            exact ⟨p,place,fun q eq => (origin q eq).2⟩,own,tops,opened⟩) R.rewrote).2.opened
    · have run := R.rewrote
      unfold katlang_kernel.rewrite.apply at run
      obtain ⟨_,_,run⟩ := returned run
      rw [ite_eq_right done] at run
      have same := Result.ok_injective run
      have one : h = b.program := congrArg (fun p => p.2.1) same
      have two : t = b.map := congrArg (fun p => p.2.2.1) same
      rw [← one,← two]
      exact opened
  intro i hit x v body row n mem
  obtain ⟨x',v',body',row',all⟩ := final i hit
  cases Option.some.inj (body.symm.trans body')
  cases Option.some.inj (row.symm.trans row')
  obtain ⟨_,_,_,drawn,_⟩ := all n mem
  refine ⟨drawn.deep.weaken (by omega),fun m p raw heads place origin => ?_⟩
  obtain ⟨p',here,known⟩ := heads_drawn heads _ drawn
  cases Option.some.inj (place.symm.trans here)
  obtain ⟨v,level,seen⟩ := known raw origin
  exact (R.firm.ground.occurrences v level raw seen)

end RustM4.Configured.SourceKeeping
