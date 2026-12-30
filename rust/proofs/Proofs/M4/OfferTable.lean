import Proofs.M4.OfferEntries

/-! The census of the initial facts writes the table of first public
declarations. Each entry is read from the graph before it is stored. The
table can therefore answer every search on a graph whose census returns. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» RustM2

variable {g : graph.Graph} {s : scope.Scopes} {self out : Facts}
variable {id : graph.Instance} {ms : List graph.Member}

theorem grown {α : Type} {t u : scope.Index α} {a b : Usize} {x : α} {fresh : Bool}
    (h : Aligned t) (run : scope.Index.insert t a b x = .ok (fresh,u)) :
    Aligned u ∧ ∀ i j y, Entry u i j y → Entry t i j y ∨ y = x := by
  obtain ⟨valid,frame⟩ := entry_frame h run
  exact ⟨valid,fun i j y mem => ((frame i j y).2 mem).imp_right fun a => a.2.2⟩

theorem Published.keep {f u : Facts} (ok : Published g f) (same : u.offered = f.offered) :
    Published g u := ⟨by rw [same];exact ok.table,by rw [same];exact ok.stored⟩

private theorem repeats {ps : Vec graph.Member} {r' : Bool} {id' : graph.Instance} (n : Nat) :
    ∀ {i : Usize} {self : Facts} {r : Bool}, i.val = n →
      Facts.duplicates_loop0 self g s id ps r i = .ok (out,id',r') →
      out.offered = self.offered ∧ id' = id := by
  induction n with
  | zero =>
    intro i self r eq run
    have no : ¬ i > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [Facts.duplicates_loop0,ite_eq_right no] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    intro i self r eq run
    have small : (core.num.Usize.saturating_sub i 1#usize).val = n := by
      rw [RustM3.sub_val]
      simp
      omega
    have yes : i > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [Facts.duplicates_loop0,ite_eq_left yes] at run
    simp only [lift,bind_ok] at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih small run
    | some m =>
      obtain ⟨p,_,run⟩ := returned run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih small run
      | some first =>
        dsimp only at run
        split at run
        · obtain ⟨⟨_,w⟩,_,run⟩ := returned run
          have eq := ih small run
          exact eq
        · exact ih small run

private theorem publics {it : Iter graph.Member} {x : Facts} {a}
    (tail : Rest it ms) (body : g.bodies.val[id.val]? = some a)
    (part : ∀ m ∈ ms, m ∈ a.properties.val) (ok : Census.Additions g id x self)
    (run : Facts.duplicates_loop1 it self g id = .ok out) :
    Census.Additions g id x out := by
  induction ms generalizing it self with
  | nil =>
    rw [Facts.duplicates_loop1,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ok
  | cons m ms ih =>
    obtain ⟨j,step,rest⟩ := more tail
    rw [Facts.duplicates_loop1,step,bind_ok] at run
    obtain ⟨p,read,run⟩ := returned run
    have later := fun m' h => part m' (List.mem_cons_of_mem _ h)
    split at run
    · obtain ⟨⟨_,w⟩,put,run⟩ := returned run
      have slot : LocatedMember g id p.name m :=
        ⟨⟨p,(Admit.property_iff g _ _).mp read,rfl⟩,a,body,part _ List.mem_cons_self⟩
      exact ih rest later (ok.step (t := {self with offered := w}) slot put) run
    exact ih rest later ok run

private theorem repeated (ok : Aligned self.offered)
    (run : Facts.duplicates self g s id = .ok out) : Census.Additions g id self out := by
  rw [Facts.duplicates] at run
  obtain ⟨a,body,run⟩ := returned run
  obtain ⟨⟨t,id',r⟩,first,run⟩ := returned run
  obtain ⟨same,eq⟩ := repeats _ rfl first
  subst id'
  have before : Census.Additions g id self t := .still ok same
  change (if r = true then _ else _) = _ at run
  split at run
  · simp only [core.slice.Slice.iter,bind_ok] at run
    exact publics (ms := a.properties.val) (by simp [Rest])
      ((Admit.body_iff g _ _).mp body) (fun _ x => x) before run
  · cases Result.ok_injective run
    exact before

private theorem branches {it : Iter graph.Member} (tail : Rest it ms)
    (run : Facts.census_loop it self g id = .ok out) : out.offered = self.offered := by
  induction ms generalizing it self with
  | nil =>
    rw [Facts.census_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons m ms ih =>
    obtain ⟨j,step,rest⟩ := more tail
    rw [Facts.census_loop,step,bind_ok] at run
    obtain ⟨p,_,run⟩ := returned run
    obtain ⟨⟨_,w⟩,_,run⟩ := returned run
    have eq := ih rest run
    exact eq

private theorem candidates {ns : List graph.Node} {it : Iter graph.Node} (tail : Rest it ns)
    (run : Facts.collect_candidates_loop it self g s id = .ok out) :
    out.offered = self.offered := by
  induction ns generalizing it self with
  | nil =>
    rw [Facts.collect_candidates_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons n ns ih =>
    obtain ⟨j,step,rest⟩ := more tail
    rw [Facts.collect_candidates_loop,step,bind_ok] at run
    obtain ⟨e,_,run⟩ := returned run
    cases kind : e.term <;> simp only [kind] at run <;> try exact ih rest run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih rest run
    | some site =>
      dsimp only at run
      split at run
      · exact ih rest run
      · obtain ⟨⟨_,w⟩,_,run⟩ := returned run
        have eq := ih rest run
        exact eq

private theorem gathered (run : Aeneas.Std.bind (Facts.summary self id)
      (fun a => if a.inferred = true then Facts.collect_candidates self g s id
        else .ok self) = .ok out) : out.offered = self.offered := by
  obtain ⟨a,_,run⟩ := returned run
  split at run
  · rw [Facts.collect_candidates] at run
    obtain ⟨l,_,run⟩ := returned run
    simp only [core.slice.Slice.iter,bind_ok] at run
    exact candidates (ns := l.occurrences.val) (by simp [Rest]) run
  · cases Result.ok_injective run
    rfl

theorem Census.additions (ok : Aligned self.offered)
    (run : Facts.census self g s id = .ok out) : Census.Additions g id self out := by
  rw [Facts.census] at run
  obtain ⟨t,first,run⟩ := returned run
  have ok := repeated ok first
  obtain ⟨l,_,run⟩ := returned run
  cases way : l.ingress with
  | none =>
    simp only [way] at run
    exact ok.keep (gathered run)
  | some how =>
    cases how with
    | Arm family k =>
      simp only [way,core.slice.Slice.iter,bind_ok] at run
      obtain ⟨a,_,run⟩ := returned run
      obtain ⟨w,walk,run⟩ := returned run
      exact (ok.keep (branches (ms := a.properties.val) (by simp [Rest]) walk)).keep (gathered run)
    | _ =>
      simp only [way] at run
      exact ok.keep (gathered run)

private theorem declared {it : Iter graph.Member} (tail : Rest it ms)
    (run : Facts.publish_loop it self g s id = .ok out) : out.offered = self.offered := by
  induction ms generalizing it self with
  | nil =>
    rw [Facts.publish_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons m ms ih =>
    obtain ⟨j,step,rest⟩ := more tail
    rw [Facts.publish_loop,step,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih rest run
    | some =>
      dsimp only at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        have same := ih rest run
        exact same
      exact ih rest run

theorem Census.fixed_offers (run : Facts.publish self g s id = .ok out) :
    out.offered = self.offered := by
  rw [Facts.publish] at run
  obtain ⟨a,_,run⟩ := returned run
  simp only [core.slice.Slice.iter,bind_ok] at run
  exact declared (ms := a.properties.val) (by simp [Rest]) run

private theorem scanned {ids : List graph.Instance} {it : Iter graph.Instance}
    (tail : Rest it ids) (ok : Published g self)
    (run : Facts.extend_loop2 it self g.levels g.next_identity g.names g.nodes g.rows g.links
      g.patterns g.bodies g.members s.levels s.order s.earlier s.start s.regions s.unused s.sites
      s.properties s.captures s.inferred s.excluded s.indexed s.module_reads 0#usize = .ok out) :
    Published g out := by
  induction ids generalizing it self with
  | nil =>
    rw [Facts.extend_loop2,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ok
  | cons id ids ih =>
    obtain ⟨j,step,rest⟩ := more tail
    have old : ¬ id < 0#usize := by simp [UScalar.lt_equiv]
    rw [Facts.extend_loop2,step,bind_ok] at run
    simp only [uncurry_apply_pair,old,↓reduceIte,bind_ok] at run
    obtain ⟨w,one,run⟩ := returned run
    obtain ⟨t,two,run⟩ := returned run
    exact ih rest (((Census.additions ok.table one).published ok).keep (Census.fixed_offers two)) run

/-- Extending the summary vector returns the input arena field for field. -/
private theorem arena {v : Vec Summary} {z}
    (run : Facts.extend_loop0 v g s = .ok z) :
    ∃ w, z = (w,g.levels,g.next_identity,g.names,g.nodes,g.rows,g.links,
      g.patterns,g.bodies,g.members) := by
  rw [Facts.extend_loop0] at run
  split at run
  next smaller =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨w,add,run⟩ := returned run
    have size : w.val.length = v.val.length + 1 := by
      simp [pushed (insert_capacity add) add]
    have lt : v.val.length < g.bodies.val.length := by simpa [UScalar.lt_equiv] using smaller
    exact arena run
  cases Result.ok_injective run
  exact ⟨v,rfl⟩
termination_by g.bodies.val.length - v.val.length
decreasing_by omega

/-- Extending fresh facts publishes only members stored in the input.
Installing the prelude and publishing names change the provider index,
while the duplicate census records the first public declaration. -/
theorem published {p : prelude.Prelude} (init : Facts.empty p = .ok self)
    (run : Facts.extend self g s = .ok out) : Published g out := by
  rw [Facts.empty] at init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,make,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  cases Result.ok_injective init
  obtain ⟨again,new,aligned,_,free⟩ := Ownership.empty graph.Member
  cases Result.ok_injective (new.symm.trans make)
  rw [Facts.extend] at run
  obtain ⟨_,grow,run⟩ := returned run
  obtain ⟨_,rfl⟩ := arena grow
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨t,decls,run⟩ := returned run
  have ok : Published g t := by
    split at decls
    · obtain ⟨_,pre,decls⟩ := returned decls
      have same := (Census.fixed_offers decls).trans (Census.fixed_offers pre)
      refine ⟨by rw [same];exact aligned,fun i n m entry => ?_⟩
      rw [same] at entry
      cases (free i n m).mpr entry
    cases Result.ok_injective decls
    exact ⟨aligned,fun i n m entry => by cases (free i n m).mpr entry⟩
  simp only [core.slice.Slice.iter,bind_ok] at run
  have zero : alloc.vec.Vec.len (alloc.vec.Vec.new Summary) = 0#usize := by simp [eqval]
  rw [zero] at run
  exact scanned (ids := s.order.val) (by simp [Rest]) ok run

end RustM4.Lookup
