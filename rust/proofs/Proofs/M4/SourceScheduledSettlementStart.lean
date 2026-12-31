import Proofs.M4.SourceScheduledSettlementFacts

/-! The facts that the first extension returns. A summary names its own
body and one written row, and a blank reference names nothing. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {d : Nat} {x y z : Facts}

/-- The rows of an inferred body are written expressions. -/
def Rowed (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ (i : Nat) l a, s.levels.val[i]? = some l → g.bodies.val[i]? = some a →
    a.kind = .Inferred → ∀ r ∈ l.written.val, Written g r.value

private theorem lone (rows : Rowed g s) {i : graph.Instance} {n : graph.Node}
    (run : lone_row g s i = .ok (some n)) : Written g n := by
  rw [lone_row] at run
  obtain ⟨a,body,run⟩ := returned run
  obtain ⟨l,level,run⟩ := returned run
  obtain ⟨b,kind,run⟩ := returned run
  cases b with
  | false => simp at run
  | true =>
    have inferred : a.kind = .Inferred := by
      generalize a.kind = k at kind ⊢
      cases k <;> simp_all
    obtain ⟨b1,_,run⟩ := returned run
    cases b1 with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at run
      split at run
      · simp at run
      split at run
      · simp at run
      obtain ⟨o,get,run⟩ := returned run
      cases o with
      | none => simp at run
      | some row =>
        obtain ⟨m,plain,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        split at run
        · cases Result.ok_injective run
          have at' : l.written.val[0]? = some row := by
            simpa [fetch,deref_val] using get
          obtain ⟨_,again,good⟩ := finishes (plain_runs (rows i.val l a
            ((SourceScheduledTables.level_iff _).mp level) ((Admit.body_iff ..).mp body) inferred
              row (List.mem_of_getElem? at')))
          cases Result.ok_injective (again.symm.trans plain)
          exact good
        simp at run

private theorem summary_new (rows : Rowed g s) {i : graph.Instance} {x : Summary}
    (run : Summary.new g s i = .ok x) : Summed g x := by
  rw [Summary.new] at run
  obtain ⟨row,first,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨a,body,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨transparent,_,run⟩ := returned run
  obtain ⟨surface,space,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨link,endpoint⟩,links,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have low := (List.getElem?_eq_some_iff.mp ((Admit.body_iff ..).mp body)).choose
  have write : ∀ n, row = some n → Written g n := fun n eq => lone rows (eq ▸ first)
  have wide : Spaced g surface := by
    split at space <;> cases Result.ok_injective space
    · trivial
    · exact low
  have ends' : Linked g link ∧ Ended g endpoint := by
    split at links <;> cases Result.ok_injective links
    · exact ⟨trivial,trivial⟩
    · exact ⟨trivial,low⟩
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact ⟨write,trivial,low,low,low,trivial,trivial,by simp,by simp⟩
    cases Result.ok_injective run
    exact ⟨write,ends'.1,ends'.2,wide,wide,trivial,trivial,by simp,by simp⟩
  cases Result.ok_injective run
  exact ⟨write,ends'.1,ends'.2,wide,wide,trivial,trivial,by simp,by simp⟩

private theorem summaries (rows : Rowed g s) : ∀ v : alloc.vec.Vec Summary,
    (∀ x ∈ v.val, Summed g x) → Returns (fun p => (∀ x ∈ p.1.val, Summed g x) ∧
      p.2 = (g.levels,g.next_identity,g.names,g.nodes,g.rows,g.links,g.patterns,g.bodies,g.members))
        (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v : alloc.vec.Vec Summary, (∀ x ∈ v.val, Summed g x) →
      Returns (fun p => (∀ x ∈ p.1.val, Summed g x) ∧ p.2 = (g.levels,g.next_identity,g.names,
        g.nodes,g.rows,g.links,g.patterns,g.bodies,g.members)) (loop v))
  · frame_admissible
  · intro loop ih v all p step
    dsimp only at step
    split at step
    · obtain ⟨x,new,step⟩ := returned step
      obtain ⟨w,add,step⟩ := returned step
      refine ih w ?_ p step
      intro y hit
      rw [appended add] at hit
      rcases List.mem_append.mp hit with old | hit
      · exact all y old
      cases List.mem_singleton.mp hit
      exact summary_new rows new
    cases Result.ok_injective step
    exact ⟨all,rfl⟩

private theorem references (nodes : alloc.vec.Vec graph.Expression) :
    ∀ v : alloc.vec.Vec Reference, v.val.length ≤ nodes.val.length → (∀ r ∈ v.val, Refers g r) →
      Returns (fun w => w.val.length = nodes.val.length ∧ ∀ r ∈ w.val, Refers g r)
        (Facts.extend_loop1 v nodes) := by
  apply Facts.extend_loop1.fixpoint_induct nodes
    (motive := fun loop => ∀ v : alloc.vec.Vec Reference, v.val.length ≤ nodes.val.length →
      (∀ r ∈ v.val, Refers g r) →
        Returns (fun w => w.val.length = nodes.val.length ∧ ∀ r ∈ w.val, Refers g r) (loop v))
  · frame_admissible
  · intro loop ih v low all p step
    dsimp only at step
    split at step
    · rename_i smaller
      have inside : v.val.length < nodes.val.length := by simpa using smaller
      obtain ⟨x,new,step⟩ := returned step
      obtain ⟨w,add,step⟩ := returned step
      refine ih w (by rw [appended add,List.length_append]; exact inside) ?_ p step
      intro y hit
      rw [appended add] at hit
      rcases List.mem_append.mp hit with old | hit
      · exact all y old
      cases List.mem_singleton.mp hit
      cases Result.ok_injective new
      exact ⟨trivial,trivial,trivial,trivial,trivial⟩
    rename_i full
    cases Result.ok_injective step
    exact ⟨Nat.le_antisymm low (by simpa using full),all⟩

private theorem names (g : graph.Graph) : ∀ o : opens.Offers, (∀ v ∈ o.declaring.val, v.val = []) →
    Returns (fun p => g.names.words.val.length ≤ p.1.val.length ∧ ∀ v ∈ p.1.val, v.val = [])
      (opens.Offers.extend_loop o g) := by
  apply opens.Offers.extend_loop.fixpoint_induct g
    (motive := fun loop => ∀ o : opens.Offers, (∀ v ∈ o.declaring.val, v.val = []) →
      Returns (fun p => g.names.words.val.length ≤ p.1.val.length ∧ ∀ v ∈ p.1.val, v.val = [])
        (loop o))
  · frame_admissible
  · intro loop ih o all p step
    dsimp only at step
    split at step
    · obtain ⟨w,add,step⟩ := returned step
      refine ih {o with declaring := w} ?_ p step
      intro y hit
      change y ∈ w.val at hit
      rw [appended add] at hit
      rcases List.mem_append.mp hit with old | hit
      · exact all y old
      cases List.mem_singleton.mp hit
      simp
    rename_i full
    cases Result.ok_injective step
    exact ⟨by simpa using full,all⟩

private theorem enrolled (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13) :
    ∀ it x, Returns (fun y => Laid ⟨v,i,n,v1,v2,v3,v4,v5,v6⟩ x y)
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
        0#usize) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 0#usize
    (motive := fun loop => ∀ it x,
      Returns (fun y => Laid ⟨v,i,n,v1,v2,v3,v4,v5,v6⟩ x y) (loop it x))
  · frame_admissible
  · intro loop ih it x y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some id =>
      have first : ¬id < 0#usize := by simp [UScalar.lt_equiv]
      obtain ⟨_,init,run⟩ := returned run
      rw [ite_eq_right first] at init
      cases Result.ok_injective init
      obtain ⟨_,step,run⟩ := returned run
      obtain ⟨_,offers,run⟩ := returned run
      exact (census_laid step).trans ((published_laid offers).trans (ih _ _ _ run))

private theorem blank {p : prelude.Prelude} {f : Facts} (start : Facts.empty p = .ok f) :
    f.references.val = [] ∧ f.offers.declaring.val = [] ∧ f.offers.provided.entries.val = [] ∧
      f.offers.answers.entries.val = [] ∧ f.offered.entries.val = [] := by
  obtain ⟨u,one,_,size,_⟩ := Ownership.empty Unit
  obtain ⟨v,two,_,none,_⟩ := Ownership.empty graph.Member
  obtain ⟨w,three,_,zero,_⟩ := Ownership.empty Resolution
  unfold Facts.empty at start
  simp only [one,two,bind_ok] at start
  obtain ⟨offers,build,start⟩ := returned start
  unfold opens.Offers.new at build
  simp only [one,three,bind_ok] at build
  cases Result.ok_injective build
  cases Result.ok_injective start
  exact ⟨by simp,by simp,by simpa using size,by simpa using zero,by simpa using none⟩

/-- The first extension returns facts whose handles are all stored. -/
theorem first_facts (rows : Rowed g s) {p : prelude.Prelude} {f t : Facts}
    (start : Facts.empty p = .ok f) (call : Facts.extend f g s = .ok t) :
    Held g t ∧ t.offers.provided.entries.val = [] ∧ t.offers.answers.entries.val = [] := by
  have keys := Lookup.Census.extended start call
  have init := Keys.fresh start
  obtain ⟨none,declaring,provided,answers,offered⟩ := blank start
  have empty : f.summaries.val = [] := List.length_eq_zero_iff.mp init.size
  have zero : alloc.vec.Vec.len f.summaries = 0#usize :=
    UScalar.eq_of_val_eq (by simp [empty])
  rw [Facts.extend] at call
  obtain ⟨⟨v,rest⟩,place,call⟩ := returned call
  obtain ⟨summed,same⟩ := summaries rows _ (by simp [empty]) _ place
  cases same
  obtain ⟨refs,blanks,call⟩ := returned call
  obtain ⟨size,refers⟩ := references (g := g) g.nodes _ (by simp [none]) (by simp [none]) _ blanks
  obtain ⟨offers,grow,call⟩ := returned call
  obtain ⟨providers,replies⟩ := extended_offers grow
  have named : g.names.words.val.length ≤ offers.declaring.val.length ∧
      ∀ v ∈ offers.declaring.val, v.val = [] := by
    rw [opens.Offers.extend] at grow
    obtain ⟨⟨_,_,_⟩,loop,grow⟩ := returned grow
    cases Result.ok_injective grow
    exact names g _ (by simp [declaring]) _ loop
  simp only [zero,ite_true] at call
  obtain ⟨x,both,call⟩ := returned call
  obtain ⟨_,top,math⟩ := returned both
  obtain ⟨_,_,call⟩ := returned call
  have laid := ((published_laid top).trans (published_laid math)).trans
    (enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call)
  refine ⟨⟨keys.size,?_,?_,?_,?_,?_,keys.provided,keys.answers,?_,keys.offered,?_,keys.absent,
    keys.candidates,keys.branches⟩,?_,?_⟩
  · rw [laid.references]; exact size
  · rw [laid.summaries]; exact summed
  · rw [laid.references]; exact refers
  · rw [laid.room]; exact named.1
  · exact laid.declaring fun v hit i mem => by simp [named.2 v hit] at mem
  · rw [laid.tables.2]
    change ∀ r ∈ offers.answers.entries.val, _
    rw [replies,answers]
    simp
  · refine laid.published ?_
    change ∀ m ∈ f.offered.entries.val, _
    rw [offered]
    simp
  · rw [laid.tables.1]
    change offers.provided.entries.val = _
    rw [providers,provided]
  rw [laid.tables.2]
  change offers.answers.entries.val = _
  rw [replies,answers]

end RustM4.Configured.SourceScheduledSettlement
