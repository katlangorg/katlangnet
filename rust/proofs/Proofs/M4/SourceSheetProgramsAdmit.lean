import Proofs.M4.SourceSheetProgramsPatch
import Proofs.M4.HostCovered
import Proofs.M4.AdmissionEntrance
import Proofs.M4.HostStage

/-! The admission pass on a program in which every algorithm below the
entry is sober. The pass has an allowance that depends on the graph, so
the meter part of the proof works on the same closed list of parts. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph

variable {g : graph.Graph} {d : ParentGraph.Network} {Q : graph.Instance → Prop}
  {root : Structural.Part} {keep : graph.Instance → Bool}

private theorem stays (table : Admit.Walk.Table g d) (here : root ∈ d.nodes) {p}
    (x : Reached d root p) : p ∈ d.nodes := by
  induction x with
  | here => exact here
  | next _ step ih =>
    obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
    exact table.closed _ ih e edge

private theorem judged {fs v} (table : Admit.Walk.Table g d)
    (own : ∀ j, preflight.Part.Body j ∈ d.nodes → Sober g j) (x : HostRules.Judges g keep fs v) :
    (∀ f ∈ fs, f.part ∈ d.nodes) → v = .Admitted := by
  induction x with
  | done => intro _; rfl
  | fault bad =>
    intro each
    have here := each _ (List.mem_cons_self ..)
    cases bad with
    | body _ _ broken => cases (own _ here).quiet broken
  | pass _ below _ ih =>
    intro each
    have here := each _ (List.mem_cons_self ..)
    refine ih fun f hit => ?_
    rcases List.mem_append.mp hit with new|old
    · obtain ⟨e,edge,eq⟩ := HostRules.below_edge table here below f new
      rw [← eq]
      exact table.closed _ here e edge
    exact each f (List.mem_cons_of_mem _ old)

/-- Without aliases no lexical context is ever recorded. -/
private theorem plain_path (flat : g.levels.val = []) {f}
    (x : HostRules.Seen g (fun _ => false) root f) : f.path = [] := by
  induction x with
  | root => rfl
  | under _ below mem ih =>
    have from_ {arcs p names n c} (nil : p = []) (hit : c ∈ HostRules.below p names n arcs) :
        c.path = [] := by
      obtain ⟨_,_,_,rfl⟩ := HostRules.mem_below.mp hit
      exact nil
    cases below with
    | @body i p n a arcs names _ _ _ _ =>
      refine from_ ?_ mem
      have ih : p = [] := ih
      simp [HostRules.inside,HostRules.outside,ih]
    | waiting _ _ =>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
    | level read _ _ _ _ => rw [flat] at read; simp at read
    | expr _ => exact from_ ih mem
    | rows _ => exact from_ ih mem
    | head => cases mem
    | patterns => cases mem

private theorem reduced {α} {xs ys : List α} (once : xs.Nodup) (part : xs ⊆ ys) (f : α → Nat) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  obtain ⟨zs,perm,sub⟩ := once.subperm part
  rw [← (perm.map f).sum_eq]
  clear perm once part
  induction sub with
  | slnil => exact le_rfl
  | cons | cons_cons => simp only [List.map_cons,List.sum_cons] at *; omega

private theorem counted {α} (xs : List α) (f : α → Nat) : xs.length ≤ (xs.map fun x => 1 + f x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

theorem fitting {xs : List Structural.Part} {n} (table : Admit.Walk.Table g d)
    (here : root ∈ d.nodes) (flat : g.levels.val = [])
    (own : ∀ j, preflight.Part.Body j ∈ d.nodes → Sober g j)
    (tour : Tour d [] [root] xs) (once : xs.Nodup)
    (cost : (d.nodes.map fun q => 1 + (d.children q).length).sum ≤ n)
    (nodes : HostRules.nodeUnits g ≤ 33554432) (links : HostRules.linkUnits g ≤ 134217728)
    (small : 7*n + 9 ≤ 16777216)
    (work : 3*n + 3 ≤ (HostRules.nodeUnits g + HostRules.linkUnits g)*1024 + 16384) :
    HostRules.FitsContexts g root := by
  have part : xs ⊆ d.nodes := fun p hit => stays table here ((Tour.exact tour p).mp hit)
  have size : xs.length ≤ n := (counted xs fun q => (d.children q).length).trans
    ((reduced once part _).trans cost)
  have no_target : ∀ j, preflight.Part.Body j ∈ d.nodes → HostRules.target g j = none :=
    fun j hit => (own j hit).target
  have submitted : ∀ j, HostRules.Submitted g d root j → preflight.Part.Body j ∈ d.nodes := by
    rintro j ⟨p,reach,stored⟩
    have mem := stays table here reach
    cases p with
    | Body i => cases Option.some.inj stored; exact mem
    | Level k => simp [Admit.Walk.stored,flat] at stored
    | _ => cases stored
  have cover : HostRules.Covers g d root (fun _ => false) [] (xs.map fun p => (p,[])) [] 0 0 := by
    refine ⟨?_,?_,?_,?_,by simp⟩
    · intro i
      refine ⟨fun bad => Bool.noConfusion bad,?_⟩
      rintro ⟨_,j,t,_,sub,hit,_⟩
      rw [no_target j (submitted j sub)] at hit
      cases hit
    · rintro q n reach ⟨i,t,rfl,hit,_⟩
      rw [no_target i (stays table here reach)] at hit
      cases hit
    · intro f seen
      have nil := plain_path flat seen
      obtain ⟨reach,_⟩ := HostRules.Seen.reached table here seen
      refine ⟨by simp [nil],[],by rw [nil]; exact .empty,?_⟩
      exact List.mem_map.mpr ⟨_,(Tour.exact tour _).mpr reach,rfl⟩
    · intro i p label seen some_
      obtain ⟨_,mem⟩ := HostRules.Seen.reached table here seen
      rw [no_target i mem] at some_
      cases some_
  have visit : ((xs.map fun p => (p,([] : HostRules.Path))).map (HostRules.visitWork g d 0 0)).sum
      ≤ 2*n := by
    have each : ∀ p ∈ xs, HostRules.visitWork g d 0 0 (p,[]) ≤ 2 * (1 + (d.children p).length) := by
      intro p hit
      have arms : HostRules.armWork g p ≤ 1 := by
        cases p with
        | Body i => exact (own i (part hit)).arms
        | _ => exact Nat.zero_le _
      have up : HostRules.parentWork g p = 0 := by
        cases p <;> simp [HostRules.parentWork,flat]
      simp only [HostRules.visitWork,up]
      omega
    have le := reduced once part (fun q => 1 + (d.children q).length)
    have double : ∀ ys : List Structural.Part, (∀ p ∈ ys, HostRules.visitWork g d 0 0 (p,[]) ≤
        2 * (1 + (d.children p).length)) →
        ((ys.map fun p => (p,([] : HostRules.Path))).map (HostRules.visitWork g d 0 0)).sum ≤
          2 * (ys.map fun q => 1 + (d.children q).length).sum := by
      intro ys
      induction ys with
      | nil => intro _; simp
      | cons y ys ih =>
        intro h
        have one := h y (List.mem_cons_self ..)
        have rest := ih fun p hit => h p (List.mem_cons_of_mem _ hit)
        simp only [List.map_cons,List.sum_cons] at rest ⊢
        omega
    have := double xs each
    omega
  have store : ((xs.map fun p => (p,([] : HostRules.Path))).map (HostRules.visitStorage g)).sum
      = 6 * xs.length := by
    have up : ∀ p, HostRules.parentWork g p = 0 := by
      intro p; cases p <;> simp [HostRules.parentWork,flat]
    clear visit cover size part tour once
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,ih,HostRules.visitStorage,up,List.length_cons]
      omega
  have word := RustM3.Driver.platform
  refine ⟨nodes,links,d,xs,fun _ => false,[],_,[],0,0,table,here,tour,cover,?_,?_⟩
  · simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.one_mul]
    have : 3*n + 3 ≤ Usize.max := by omega
    refine le_min ?_ ?_ <;> omega
  · rw [store]
    simp only [List.length_nil,Nat.zero_div,Nat.zero_add,Nat.mul_one]
    omega

private theorem short_level {p} (own : ∀ j, p = preflight.Part.Body j → Sober g j)
    (flat : g.levels.val = []) : Admit.Walk.sameLevel g p = none := by
  have few : (Admit.Walk.group g p).length ≤ 1 := by
    cases p with
    | Body j =>
      obtain ⟨a,_,_,read,_,_,few,_⟩ := (own j rfl).parts
      simpa [Admit.Walk.group,Admit.Walk.stored,read] using few
    | Level k => simp [Admit.Walk.group,Admit.Walk.stored,flat]
    | _ => simp [Admit.Walk.group,Admit.Walk.stored]
  have few := (List.length_filterMap_le (Admit.Walk.site g) (Admit.Walk.group g p)).trans few
  unfold Admit.Walk.sameLevel Duplicate.candidate
  generalize (Admit.Walk.group g p).filterMap (Admit.Walk.site g) = zs at few
  match zs, few with
  | [],_ => rfl
  | [_],_ => simp [Duplicate.second]
  | _::_::_,h => simp at h

private theorem single_stamps {xs : List Structural.Part} (once : xs.Nodup)
    (own : ∀ j, preflight.Part.Body j ∈ xs → Q j)
    (apart : ∀ j k x y, Q j → Q k → g.bodies.val[j.val]? = some x → g.bodies.val[k.val]? = some y →
      x.identity = y.identity → j = k) : (Admit.Walk.stamps g xs).Nodup := by
  have source : ∀ p s, Admit.Walk.written g p = some s → ∃ a, p = .Body s.1 ∧
      g.bodies.val[s.1.val]? = some a ∧ s.2 = a.identity := by
    intro p s hit
    cases p with
    | Body j =>
      simp only [Admit.Walk.written] at hit
      cases read : g.bodies.val[j.val]? with
      | none => simp [read] at hit
      | some a =>
        simp only [read,Option.bind_eq_bind,Option.bind_some] at hit
        split at hit
        · cases hit
        cases Option.some.inj hit
        exact ⟨a,rfl,read,rfl⟩
    | _ => cases hit
  unfold Admit.Walk.stamps
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have later := ih (List.nodup_cons.mp once).2 fun j hit => own j (List.mem_cons_of_mem _ hit)
    cases here : Admit.Walk.written g p with
    | none => simpa only [List.filterMap_cons,here] using later
    | some s =>
      simp only [List.filterMap_cons,here,List.map_cons]
      refine List.nodup_cons.mpr ⟨fun bad => ?_,later⟩
      obtain ⟨z,mem,eq⟩ := List.mem_map.mp bad
      obtain ⟨q,hit,made⟩ := List.mem_filterMap.mp mem
      obtain ⟨a,rfl,atA,one⟩ := source p s here
      obtain ⟨b,rfl,atB,two⟩ := source q z made
      have same := apart _ _ _ _ (own _ (List.mem_cons_self ..)) (own _ (List.mem_cons_of_mem _ hit))
        atA atB (by rw [← one,← two]; exact eq.symm)
      exact (List.nodup_cons.mp once).1 (same ▸ hit)

/-- The admission pass accepts a program whose entry leads only to sober
algorithms with different identities. -/
theorem admitted {h : graph.Graph} {i : graph.Node} {acc : Slice host.Access} {v n}
    (stored : Host.Storage.Addressed h h.bodies.val.length) (flat : h.levels.val = [])
    (direct : ∀ a ∈ h.bodies.val, a.pending = false) (names : Admit.Walk.total h ≤ Usize.max)
    (words : h.names.words.val.length < Usize.max)
    (slots : 2 * h.patterns.val.length < Usize.max)
    (inside : i.val < h.nodes.val.length)
    (patch : ∀ c, Wired h c → Has h c Q (.Expr i) 8 n)
    (own : ∀ j, Q j → Sober h j)
    (apart : ∀ j k x y, Q j → Q k → h.bodies.val[j.val]? = some x → h.bodies.val[k.val]? = some y →
      x.identity = y.identity → j = k)
    (nodes : HostRules.nodeUnits h ≤ 33554432) (links : HostRules.linkUnits h ≤ 134217728)
    (small : 7*n + 9 ≤ 16777216)
    (work : 3*n + 3 ≤ (HostRules.nodeUnits h + HostRules.linkUnits h)*1024 + 16384)
    (call : admission.check_program h acc (.Expression i) = .ok (v,h)) : v = .Admitted := by
  obtain ⟨a,r,layout,spec,vertices,same,edges⟩ := stored.describe
  have within : ∀ p, p ∈ r.nodes ↔ Host.Storage.InRange h p := fun p => by
    rw [same,vertices]; exact Host.Storage.within h p
  have start : preflight.Part.Expr i ∈ r.nodes := (within _).mpr inside
  obtain ⟨full,names_,_,order,bounded,closed⟩ := SourceAdmission.network spec start
  have wired : Wired h full.children := ⟨flat,fun p hit => (order p ((within p).mpr hit)).1,
    fun p hit e edge => (within _).mp (closed p ((within p).mpr hit) e edge)⟩
  obtain ⟨L,p⟩ := patch _ wired
  have known : ∀ q ∈ L, q ∈ r.nodes := fun q hit => (within q).mpr (p.low q hit).inside
  have length : L.length ≤ n := (counted L fun q => (full.children q).length).trans p.cost
  have word := RustM3.Driver.platform
  have tower : ∀ q ∈ L, Below a q 300 := fun q hit =>
    (p.low q hit).fits layout flat 8 q 300 (by rw [← same]; exact known q hit) (by omega)
  have table : Admit.Walk.Table h ⟨L,full.children⟩ := by
    refine ⟨⟨by dsimp only; omega,names⟩,direct,?_,fun q hit => (order q (known q hit)).1,
      p.shut,fun q hit => bounded q (known q hit),?_,a,layout,fun q hit =>
        ⟨by rw [← same]; exact known q hit,tower q hit,
          by rw [← edges]; exact (order q (known q hit)).2⟩⟩
    · intro k l hit
      rw [flat] at hit
      simp at hit
    · intro q _ q' _ j one two
      have body : ∀ q : Structural.Part, Admit.Walk.stored h q = some j → q = .Body j := by
        intro q hit
        cases q with
        | Body k => cases Option.some.inj hit; rfl
        | Level k => simp [Admit.Walk.stored,flat] at hit
        | _ => cases hit
      rw [body q one,body q' two]
  have here : Admit.start (.Expression i) ∈ (⟨L,full.children⟩ : ParentGraph.Network).nodes := p.here
  have sober : ∀ j, preflight.Part.Body j ∈ L → Sober h j := fun j hit => own j (p.own j hit)
  obtain ⟨s,scan,seq,sv⟩ := Admit.Walk.survey table here
  obtain ⟨xs,tour,once,result⟩ := seq.visit
  have part : xs ⊆ L := fun q hit => stays table here ((Tour.exact tour q).mp hit)
  have single : s.repeated = false := result.collision.mpr
    (single_stamps (Q := Q) once (fun j hit => p.own j (part hit)) apart)
  have unique : s.duplicate = none := by
    rw [result.duplicate]
    refine List.findSome?_eq_none_iff.mpr fun q hit => short_level (fun j eq => ?_) flat
    exact sober j (eq ▸ part hit)
  have calm : admission.declarations.conflict h acc s = .ok none := by
    rw [admission.declarations.conflict,single]
    rfl
  rcases SourceAdmission.no_parents flat call with ⟨err,bad,_⟩|⟨_,ps,_,_,clean,trace⟩
  · obtain ⟨_,passed⟩ := (check_iff layout (by rw [← same]; exact start)
      standard.2.2.1).mpr (by rw [standard.1]; exact tower _ p.here)
    cases Result.ok_injective (passed.symm.trans bad)
  cases trace with
  | provenance bad => cases Result.ok_injective (clean.symm.trans bad)
  | declaration _ again bad _ =>
    cases Result.ok_injective (scan.symm.trans again)
    cases Result.ok_injective (calm.symm.trans bad)
  | duplicate _ again _ bad _ =>
    cases Result.ok_injective (scan.symm.trans again)
    rw [unique] at bad
    cases bad
  | validation _ again _ _ check =>
    cases Result.ok_injective (scan.symm.trans again)
    obtain ⟨v',go,_,measured,out⟩ := HostRules.measured_stage table here scan stored.patternsAt
      (fun a hit => (stored.entries a hit).2.1) slots words
    cases Result.ok_injective (check.symm.trans go)
    rcases out with ⟨⟨_,stop,_,_,rfl⟩,_⟩|⟨keep,_,verdict⟩
    · have fits := fitting table here flat sober tour once p.cost nodes links small work
      have stock : HostRules.Stocked h h.names.words.val.length := by
        refine ⟨⟨words,slots⟩,fun a hit => (stored.entries a hit).2.1,?_⟩
        intro ps there q mem b eq
        have ok := (stored.patternsAt ps there q mem).1
        unfold HeadRules.capture at eq
        cases kind : q.kind <;> simp only [kind,reduceCtorEq,Option.some.injEq] at eq
        subst eq
        rw [kind] at ok
        exact ok
      obtain ⟨_,_,_,ready,loop,bad⟩ := HostRules.Allowance.ready fits scan stock measured
      rw [ready.safe loop] at bad
      cases bad
    · exact judged table sober verdict fun f hit => by cases List.mem_singleton.mp hit; exact p.here

end RustM4.Sheet.SourceSheetPrograms
