import Proofs.M4.HeadStep

/-! One pass over a head, with every shared group opened at most twice,
reports exactly what the written forest requires. The forest can be
exponentially longer than the pass. -/

namespace RustM4.HeadRules

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {top ps : List graph.Pattern} {done xs : List Item}
  {s : signature.shapes.Validity} {active : List graph.Patterns} {zs : Assoc.Rows Unit}
  {names : Assoc.Rows graph.Mode} {w : Nat} {head : graph.Patterns}

/-- A closed group has written its forest once or twice. -/
def Paid (g : graph.Graph) (done : List Item) (c k : Usize) : Prop :=
  ∃ inner ys, Patterns.Contents g (some c) inner ∧ Unfold g false inner ys ∧
    inner ∈ done.map (·.level) ∧ (if k = 0#usize then ys else ys ++ ys).Sublist done

theorem Paid.more {c k : Usize} (h : Paid g done c k) (xs : List Item) : Paid g (done ++ xs) c k := by
  obtain ⟨inner,ys,read,unfold,seen,part⟩ := h
  exact ⟨inner,ys,read,unfold,by simp only [List.map_append,List.mem_append];exact .inl seen,
    part.trans (List.sublist_append_left _ _)⟩

structure Ledger (g : graph.Graph) (active : List graph.Patterns) (done : List Item)
    (zs : Assoc.Rows Unit) : Prop where
  keys : ∀ z ∈ zs, z.1.1.val < g.patterns.val.length ∧ (z.1.2 = 0#usize ∨ z.1.2 = 1#usize)
  paid : ∀ z ∈ zs, z.1.1 ∈ active ∨ Paid g done z.1.1 z.1.2

theorem few {t : scope.Index Unit} (holds : Assoc.Holds t zs) (h : Ledger g active done zs) :
    zs.length ≤ 2 * g.patterns.val.length := by
  refine holds.limit (fun k => 2 * k.1.val + k.2.val) ?_ ?_
  · intro x mx y my eq
    have a := (h.keys x mx).2
    have b := (h.keys y my).2
    apply Prod.ext <;> apply eqval.mpr <;> rcases a with a | a <;> rcases b with b | b <;>
      simp only [a,b] at eq ⊢ <;> simp at eq ⊢ <;> omega
  · intro x mx
    obtain ⟨lt,k⟩ := h.keys x mx
    rcases k with k | k <;> simp only [k] <;> simp <;> omega

structure State (g : graph.Graph) (top : List graph.Pattern) (w : Nat) (active : List graph.Patterns)
    (done : List Item) (s : signature.shapes.Validity) (names : Assoc.Rows graph.Mode)
    (zs : Assoc.Rows Unit) : Prop where
  noted : Noted (top :: done.map (·.level)) done s
  named : Named done w s.names names
  holds : Assoc.Holds s.groups zs
  ledger : Ledger g active done zs

/-- Limits of the machine words that number names and groups. -/
structure Fits (g : graph.Graph) (w : Nat) : Prop where
  names : w < Usize.max
  groups : 2 * g.patterns.val.length < Usize.max

private theorem known {inner : List graph.Pattern} (mem : inner ∈ done.map (·.level)) :
    crowd (top :: done.map (·.level)) =
      crowd (top :: (done.map (·.level) ++ [inner])) := by
  rw [← List.cons_append,crowd_append]
  cases e : crowd (top :: done.map (·.level)) with
  | some _ => rfl
  | none =>
    simp only [crowd,Option.map_eq_none_iff,List.findSome?_eq_none_iff] at e
    simp [crowd,e inner (List.mem_cons_of_mem _ mem)]

private theorem seen {c k : Usize} {t : scope.Index Unit} (holds : Assoc.Holds t zs)
    (h : Assoc.find zs c k ≠ none) : ((c,k),()) ∈ zs := by
  obtain ⟨u,eq⟩ := Option.ne_none_iff_exists'.mp h
  exact (Assoc.member holds.keys).mp eq

private theorem plus (x : Usize) (h : x.val < Usize.max) :
    (core.num.Usize.saturating_add x 1#usize).val = x.val + 1 := by
  simpa using RustM3.add_val x 1#usize (by simp;omega)

private theorem items {id : graph.Patterns} {v : Vec graph.Pattern}
    (read : g.patterns.val[id.val]? = some v) :
    graph.Graph.items g id = .ok (alloc.vec.Vec.deref v) := by
  have d : (alloc.vec.Vec.deref g.patterns).val = g.patterns.val := Slice.from_val _ _
  simp [graph.Graph.items,fetch,d,read]

/-- The flags of a pattern that is not a capture, then its group. -/
private theorem group {p : graph.Pattern} {c : graph.Patterns} {v : Vec graph.Pattern}
    (down : Patterns.child p = some c) (read : g.patterns.val[c.val]? = some v) (o : Bool) :
    ∃ t, t.result = marked s p v.val ∧ t.names = s.names ∧ t.groups = s.groups ∧
      t.repeated = s.repeated ∧ t.multiple = s.multiple ∧ t.pending = s.pending ∧
      signature.shapes.Validity.visit s g p o = signature.shapes.Validity.enter t g c := by
  have inside : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  obtain ⟨r,one,flag⟩ := singleton (alloc.vec.Vec.deref v)
  rw [inside] at flag
  cases kind : p.kind with
  | Bind | Number | Text | Boolean => simp [Patterns.child,kind] at down
  | List d =>
    simp only [Patterns.child,kind,Option.some.injEq] at down
    subst d
    refine ⟨s,?_,rfl,rfl,rfl,rfl,rfl,by simp [signature.shapes.Validity.visit,kind]⟩
    simp [marked,sequence,literal,packed,kind]
  | Unpack d =>
    simp only [Patterns.child,kind,Option.some.injEq] at down
    subst d
    refine ⟨{s with result := {s.result with unpack := true}},?_,rfl,rfl,rfl,rfl,rfl,
      by simp [signature.shapes.Validity.visit,kind]⟩
    simp [marked,sequence,literal,packed,kind]
  | Sequence d =>
    simp only [Patterns.child,kind,Option.some.injEq] at down
    subst d
    refine ⟨{s with result := marked s p v.val},rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    simp only [signature.shapes.Validity.visit,kind,marked,sequence,literal,packed,Bool.true_and,
      Bool.or_false]
    cases rule : s.result.rule <;> cases f : single v.val <;> rw [f] at flag <;>
      simp [items read,one,flag]

theorem walk (fits : Fits g w) (h : Unfold g o ps xs) :
    ∀ {list : graph.Patterns} {i : Usize} {v : Vec graph.Pattern}
      {rest : List (graph.Patterns × Usize)} {active : List graph.Patterns} {done : List Item}
      {s : signature.shapes.Validity} {names : Assoc.Rows graph.Mode} {zs : Assoc.Rows Unit},
      g.patterns.val[list.val]? = some v → v.val.drop i.val = ps → o = decide (list = head) →
      active.Nodup → (∀ c ∈ active, c.val < g.patterns.val.length) →
      rest.length + 1 ≤ active.length → head ∈ active →
      (∀ x ∈ xs, ∀ c, Patterns.child x.pattern = some c → c ∉ active) →
      (∀ b ∈ captures xs, b.name.val < w) →
      Stack s.pending ((list,i)::rest) → State g top w active done s names zs →
      ∃ t ns us, signature.shapes.Validity.check_levels_loop s g head =
          signature.shapes.Validity.check_levels_loop t g head ∧
        Stack t.pending rest ∧ State g top w active (done ++ xs) t ns us ∧
        ∀ z ∈ us, z ∈ zs ∨ ∃ x ∈ xs, Patterns.child x.pattern = some z.1.1 := by
  induction h with
  | nil =>
    intro list i v rest active done s names zs read at_ _ _ _ _ _ _ _ work st
    obtain ⟨p,pop,left⟩ := Stack.pop work
    have none : v.val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      exact List.drop_eq_nil_iff.mp at_
    refine ⟨{s with pending := p},names,zs,?_,left,?_,fun z mem => .inl mem⟩
    · conv => lhs; rw [signature.shapes.Validity.check_levels_loop]
      simp [pop,items read,fetch,none]
    · rw [List.append_nil]
      exact ⟨⟨st.noted.repeated,st.noted.multiple,st.noted.rule,st.noted.singleton,
        st.noted.first,st.noted.binds,st.noted.direct,st.noted.refers,st.noted.misplaced,
        st.noted.literal,st.noted.packed⟩,st.named,st.holds,st.ledger⟩
  | @cons o p ps inner below rows here unfold tail ih jh =>
    intro list i v rest active done s names zs read at_ outer fresh inside depth held apart_ small
      work st
    have got : v.val[i.val]? = some p := by
      have := congrArg (·[0]?) at_
      simpa using this
    have next : v.val.drop (i.val+1) = ps := by
      have := congrArg (List.drop 1) at_
      simpa [List.drop_drop,Nat.add_comm] using this
    have bound : i.val < v.val.length := (List.getElem?_eq_some_iff.mp got).choose
    have size := v.property
    have step := plus i (by omega)
    have lists : active.length ≤ g.patterns.val.length := by
      have := (fresh.map (f := UScalar.val) (fun _ _ eq => eqval.mpr eq)).length_le_of_subset
        (l₂ := List.range g.patterns.val.length) (by
          intro n mem
          obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
          exact List.mem_range.mpr (inside c mc))
      simpa using this
    have groups := fits.groups
    obtain ⟨p1,pop,left⟩ := Stack.pop work
    obtain ⟨p2,put,ready⟩ := left.push (list,core.num.Usize.saturating_add i 1#usize) (by omega)
    have unroll (t : signature.shapes.Validity)
        (run : signature.shapes.Validity.visit {s with pending := p2} g p (list = head) = .ok t) :
        signature.shapes.Validity.check_levels_loop s g head =
          signature.shapes.Validity.check_levels_loop t g head := by
      conv => lhs; rw [signature.shapes.Validity.check_levels_loop]
      simp [pop,items read,fetch,got,lift,put,run]
    let x : Item := ⟨o,p,inner⟩
    have after : ∀ {t ns us} {middle : List Item}, Stack t.pending
          ((list,core.num.Usize.saturating_add i 1#usize)::rest) →
        State g top w active middle t ns us →
        ∃ u ms vs, signature.shapes.Validity.check_levels_loop t g head =
            signature.shapes.Validity.check_levels_loop u g head ∧
          Stack u.pending rest ∧ State g top w active (middle ++ rows) u ms vs ∧
          ∀ z ∈ vs, z ∈ us ∨ ∃ x ∈ rows, Patterns.child x.pattern = some z.1.1 := by
      intro t ns us middle work' st'
      exact jh read (by rw [step];exact next) outer fresh inside depth held
        (fun y mem => apart_ y (by simp [mem])) (fun b mem => small b (by
          simp only [captures,List.filterMap_cons,List.filterMap_append]
          split <;> simp [captures] at mem ⊢ <;> grind)) work' st'
    cases down : Patterns.child p with
    | none =>
      rw [down] at here
      cases here
      cases unfold
      simp only [List.nil_append]
      cases kind : p.kind with
      | Bind b =>
        obtain ⟨t,us,run,sameGroups,samePending,sameMultiple,result,again,named⟩ :=
          bind_run (s := {s with pending := p2}) st.named fits.names b kind (decide (list = head))
            (small b (by simp [captures,capture,kind]))
        rw [← outer] at run result named
        have noted : Noted (top :: (done ++ [x]).map (·.level)) (done ++ [x]) t := by
          have base := Noted.bind (o := o) (s := {s with pending := p2})
            (levels := top :: done.map (·.level))
            ⟨st.noted.repeated,st.noted.multiple,st.noted.rule,st.noted.singleton,
              st.noted.first,st.noted.binds,st.noted.direct,st.noted.refers,st.noted.misplaced,
              st.noted.literal,st.noted.packed⟩ b kind sameMultiple result again
          refine ⟨base.repeated,?_,base.rule,base.singleton,base.first,base.binds,base.direct,
            base.refers,base.misplaced,base.literal,base.packed⟩
          rw [base.multiple,List.map_append,← List.cons_append,crowd_append]
          simp [x,crowd,pair]
        have state : State g top w active (done ++ [x]) t us zs :=
          ⟨noted,named,by rw [sameGroups];exact st.holds,st.ledger.keys,
            fun z mem => (st.ledger.paid z mem).imp id (fun h => h.more _)⟩
        obtain ⟨u,ms,vs,runs,back,result',origin⟩ := after (by rw [samePending];exact ready) state
        refine ⟨u,ms,vs,(unroll t (by simp [signature.shapes.Validity.visit,kind,run,← outer])).trans
          runs,back,by simpa [x] using result',fun z mem => ?_⟩
        exact (origin z mem).imp id (fun ⟨y,m,e⟩ => ⟨y,by simp [m],e⟩)
      | Sequence | List | Unpack => simp [Patterns.child,kind] at down
      | Number | Text | Boolean =>
        let t : signature.shapes.Validity :=
          {s with pending := p2, result := {s.result with literal := true}}
        have noted : Noted (top :: (done ++ [x]).map (·.level)) (done ++ [x]) t := by
          refine st.noted.mark (inner := []) (by simp [capture,kind]) rfl ?_ ?_
          · rw [List.map_append,← List.cons_append,crowd_append]
            simp [x,crowd,pair,t,st.noted.multiple]
          · simp [t,marked,sequence,literal,packed,kind]
        have state : State g top w active (done ++ [x]) t names zs := by
          refine ⟨noted,?_,st.holds,st.ledger.keys,
            fun z mem => (st.ledger.paid z mem).imp id (fun h => h.more _)⟩
          refine ⟨st.named.holds,fun n => ?_,st.named.keys⟩
          rw [st.named.reads,captures_append]
          simp [x,captures,capture,kind]
        obtain ⟨u,ms,vs,runs,back,result',origin⟩ := after ready state
        refine ⟨u,ms,vs,(unroll t (by simp [signature.shapes.Validity.visit,kind,t])).trans runs,
          back,by simpa [x] using result',fun z mem => ?_⟩
        exact (origin z mem).imp id (fun ⟨y,m,e⟩ => ⟨y,by simp [m],e⟩)
    | some c =>
      rw [down] at here
      obtain ⟨cv,cread,ceq⟩ := here
      subst inner
      have free : capture p = none := by
        cases kind : p.kind <;> simp [Patterns.child,capture,kind] at down ⊢
      have outside : c ∉ active := apart_ x (by simp [x]) c down
      have ground : c.val < g.patterns.val.length := (List.getElem?_eq_some_iff.mp cread).choose
      have clear := HeadRules.apart ⟨cv,cread,rfl⟩ unfold
      have amount := few st.holds st.ledger
      obtain ⟨m,result,sameNames,sameGroups,again,sameMultiple,samePending,shape⟩ :=
        group (s := {s with pending := p2}) down cread (decide (list = head))
      obtain ⟨t,us,run,holds,names',again',result',choice⟩ :=
        enter (s := m) cread (by rw [samePending];exact ready) (by simp;omega)
          (by rw [sameGroups];exact st.holds) (by omega)
      have flagged (more) (crowded : t.multiple = crowd more) : Noted more (done ++ [x]) t :=
        st.noted.mark free (again'.trans again) crowded (result'.trans result)
      have silent : captures [x] = [] := by simp [captures,x,free]
      have named : Named (done ++ [x]) w t.names names := by
        refine ⟨by rw [names',sameNames];exact st.named.holds,fun n => ?_,st.named.keys⟩
        rw [st.named.reads,captures_append,silent,List.append_nil]
      have hop := unroll t (by rw [shape,run])
      have sub (y : Item) (mem : y ∈ below) : y ∈ x::(below ++ rows) := by simp [mem]
      rcases choice with ⟨one,two,eq,crowded,stack⟩ | ⟨k,slot,absent,eq,crowded,stack⟩
      · subst us
        have paid := (st.ledger.paid _ (seen st.holds two)).resolve_left outside
        obtain ⟨inner,ys,iread,iunfold,level,twice⟩ := paid
        have same' := HeadRules.same iread ⟨cv,cread,rfl⟩
        subst inner
        have alike := unique iunfold unfold
        subst ys
        simp only [show (1#usize = 0#usize) = False by simp,↓reduceIte] at twice
        have twice' := twice.trans (List.sublist_append_left done [x])
        have base := flagged (top :: (done ++ [x]).map (·.level)) (by
          rw [crowded,sameMultiple,st.noted.multiple,known level]
          simp [x])
        have full := base.absorb twice'
        have state : State g top w active (done ++ [x] ++ below) t names zs := by
          refine ⟨⟨full.repeated,?_,full.rule,full.singleton,full.first,full.binds,full.direct,
            full.refers,full.misplaced,full.literal,full.packed⟩,named.absorb twice',holds,
            st.ledger.keys,fun z mem => (st.ledger.paid z mem).imp id
              (fun h => (h.more [x]).more below)⟩
          rw [full.multiple,List.map_append (l₁ := done ++ [x]),← List.cons_append,crowd_append]
          cases e : crowd (top :: (done ++ [x]).map (·.level)) with
          | some _ => rfl
          | none =>
            simp only [crowd,Option.map_eq_none_iff,List.findSome?_eq_none_iff] at e
            have blank : crowd (below.map (·.level)) = none := by
              simp only [crowd,Option.map_eq_none_iff,List.findSome?_eq_none_iff,List.mem_map]
              rintro l ⟨y,mem,rfl⟩
              refine e _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,?_,rfl⟩))
              exact twice'.subset (List.mem_append_left _ mem)
            rw [blank];rfl
        obtain ⟨u,ms,vs,runs,back,final,origin⟩ := after stack state
        refine ⟨u,ms,vs,hop.trans runs,back,by simpa [x] using final,fun z mem => ?_⟩
        exact (origin z mem).imp id (fun ⟨y,m,e⟩ => ⟨y,by simp [m],e⟩)
      · have opened : State g top w (c::active) (done ++ [x]) t names us := by
          refine ⟨flagged _ ?_,named,holds,?_,?_⟩
          · rw [crowded,sameMultiple,st.noted.multiple,List.map_append,← List.cons_append,
              crowd_append]
            rfl
          · subst us
            intro z mem
            rcases List.mem_append.mp mem with mem | mem
            · exact st.ledger.keys z mem
            · rw [List.mem_singleton] at mem
              subst z
              exact ⟨ground,slot.imp id And.left⟩
          · subst us
            intro z mem
            rcases List.mem_append.mp mem with mem | mem
            · exact (st.ledger.paid z mem).imp (List.mem_cons_of_mem _) (fun h => h.more _)
            · rw [List.mem_singleton] at mem
              subst z
              exact .inl List.mem_cons_self
        have other : c ≠ head := fun eq => outside (eq ▸ held)
        obtain ⟨u,ms,vs,runs,back,inner',origin⟩ :=
          ih cread (by simp) (by simp [other]) (List.nodup_cons.mpr ⟨outside,fresh⟩)
            (by
              intro d mem
              rcases List.mem_cons.mp mem with eq | mem
              · exact eq ▸ ground
              · exact inside d mem)
            (by simp;omega) (List.mem_cons_of_mem _ held)
            (by
              intro y mem d down'
              rw [List.mem_cons,not_or]
              exact ⟨fun eq => clear y mem (eq ▸ down'),apart_ y (sub y mem) d down'⟩)
            (fun b mem => small b (by
              simp only [captures,List.filterMap_cons,List.filterMap_append]
              split <;> simp [captures] at mem ⊢ <;> grind)) stack opened
        have closed : State g top w active (done ++ [x] ++ below) u ms vs := by
          refine ⟨inner'.noted,inner'.named,inner'.holds,inner'.ledger.keys,fun z mem => ?_⟩
          rcases inner'.ledger.paid z mem with held' | paid
          · rcases List.mem_cons.mp held' with eq' | held'
            · rcases origin z mem with old | ⟨y,my,down'⟩
              · subst us
                rcases List.mem_append.mp old with old | new
                · refine .inr (((st.ledger.paid z old).resolve_left ?_).more [x] |>.more below)
                  exact eq' ▸ outside
                · rw [List.mem_singleton] at new
                  subst z
                  refine .inr ⟨cv.val,below,⟨cv,cread,rfl⟩,unfold,by simp [x],?_⟩
                  rcases slot with eq' | ⟨eq',one⟩
                  · subst k
                    simp
                  · subst k
                    simp only [show (1#usize = 0#usize) = False by simp,↓reduceIte]
                    obtain ⟨inner,ys,iread,iunfold,_,once⟩ :=
                      (st.ledger.paid _ (seen st.holds one)).resolve_left outside
                    have same' := HeadRules.same iread ⟨cv,cread,rfl⟩
                    subst inner
                    have alike := unique iunfold unfold
                    subst ys
                    simp only [↓reduceIte] at once
                    exact (once.trans (List.sublist_append_left done [x])).append
                      (List.Sublist.refl below)
              · exact (clear y my (eq' ▸ down')).elim
            · exact .inl held'
          · exact .inr paid
        obtain ⟨u',ms',vs',runs',back',final,origin'⟩ := after back closed
        refine ⟨u',ms',vs',hop.trans (runs.trans runs'),back',by simpa [x] using final,
          fun z mem => ?_⟩
        rcases origin' z mem with old | ⟨y,my,e⟩
        · rcases origin z old with old | ⟨y,my,e⟩
          · subst us
            rcases List.mem_append.mp old with old | new
            · exact .inl old
            · rw [List.mem_singleton] at new
              subst z
              exact .inr ⟨x,by simp [x],down⟩
          · exact .inr ⟨y,by simp [my],e⟩
        · exact .inr ⟨y,by simp [my],e⟩

/-- A head with any amount of sharing gets the report of its written
forest. The premises only bound the arena and its name table. -/
theorem inspect {id : graph.Patterns} {v : Vec graph.Pattern} (fits : Fits g w)
    (read : g.patterns.val[id.val]? = some v) (h : Unfold g true v.val xs)
    (small : ∀ b ∈ captures xs, b.name.val < w) :
    ∃ r, signature.shapes.inspect g id = .ok r ∧ Report v.val xs r := by
  have inside : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  have first := multiple (alloc.vec.Vec.deref v)
  rw [inside] at first
  obtain ⟨n0,newNames,holdsNames⟩ := Assoc.fresh graph.Mode
  obtain ⟨g0,newGroups,holdsGroups⟩ := Assoc.fresh Unit
  obtain ⟨q0,newWork,blank⟩ := Stack.fresh (graph.Patterns × Usize)
  obtain ⟨q1,put,ready⟩ := blank.push (id,0#usize) (by simp;have := RustM2.room;omega)
  have ground : id.val < g.patterns.val.length := (List.getElem?_eq_some_iff.mp read).choose
  let s : signature.shapes.Validity := ⟨n0,g0,none,crowd [v.val],q1,
    ⟨none,none,none,false,false,false,false,false,false⟩⟩
  have start : State g v.val w [id] [] s [] [] := by
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨holdsNames,fun n => rfl,by simp⟩,
      holdsGroups,by simp,by simp⟩
  have clear : ∀ x ∈ xs, ∀ c, Patterns.child x.pattern = some c → c ∉ [id] := by
    intro x mem c down eq
    rw [List.mem_singleton] at eq
    subst c
    obtain ⟨ys,again,unfold,lt⟩ := shorter h x mem id down
    have same' := HeadRules.same again ⟨v,read,rfl⟩
    rw [same'] at unfold
    have flip : ∀ {o' : Bool} {qs : List graph.Pattern} {ws : List Item}, Unfold g o' qs ws →
        ∀ {o'' bs}, Unfold g o'' qs bs → ws.length = bs.length := by
      intro o' qs ws one
      induction one with
      | nil => intro o'' bs two;cases two;rfl
      | cons here below _ _ jh =>
        intro o'' bs two
        cases two with
        | cons there below' rest' =>
          cases HeadRules.same here there
          cases unique below below'
          simp [jh rest']
    rw [flip unfold h] at lt
    exact Nat.lt_irrefl _ lt
  obtain ⟨t,ns,us,run,empty,out,_⟩ := walk (head := id) (top := v.val) fits h read (by simp)
    (by simp) (by simp) (by simpa using ground) (by simp) (by simp) clear small ready start
  rw [List.nil_append] at out
  have stop : signature.shapes.Validity.check_levels_loop t g id =
      .ok (t.names,t.groups,t.repeated,t.multiple,t.pending,t.result) := by
    rw [signature.shapes.Validity.check_levels_loop,Stack.nil empty]
    simp
  have level : signature.shapes.Validity.check_levels s g id = .ok t := by
    simp [signature.shapes.Validity.check_levels,run,stop]
  have total : crowded v.val xs = t.multiple := by rw [out.noted.multiple];rfl
  have verdict : ∃ r, signature.shapes.inspect g id = .ok {t.result with rule := r} ∧
      r = violation v.val xs := by
    simp only [signature.shapes.inspect,newNames,newGroups,newWork,put,items read,first,bind_ok]
    change ∃ r, (Aeneas.Std.bind (signature.shapes.Validity.check_levels s g id) _) = _ ∧ _
    rw [level,bind_ok]
    have rule := out.noted.rule
    have same (r) (eq : t.result.rule = r) : t.result = {t.result with rule := r} := by
      subst eq
      rfl
    simp only [rule,violation,total,← out.noted.repeated]
    cases found : xs.any lone with
    | true =>
      simp
      exact same _ (by simpa [found] using rule)
    | false => cases t.multiple <;> cases t.repeated <;> simp
  obtain ⟨r,done',eq⟩ := verdict
  exact ⟨_,done',eq,out.noted.singleton,out.noted.first,out.noted.binds,out.noted.direct,
    out.noted.refers,out.noted.misplaced,out.noted.literal,out.noted.packed⟩

end RustM4.HeadRules
