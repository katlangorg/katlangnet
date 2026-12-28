import Proofs.M4.TreePlaces

/-! The declaration pass meets a part once, at the first place that the
part has in the canonical tree. An observation of single parts therefore
finds its first answer at the same place in both orders. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open CoreTree (Item places)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {d : Network} {root p q : preflight.Part} {α : Type} {look : preflight.Part → Option α}
  {see : Item → Option α} {seen anc rest out ps : List preflight.Part}

theorem places_snoc {x z y : Item} (one : z ∈ places x) (two : y ∈ CoreTree.parts z) :
    y ∈ places x := by
  induction x using CoreTree.grow with
  | step x ih =>
    rw [CoreTree.places_eq] at one
    rcases List.mem_cons.mp one with rfl|one
    · exact CoreTree.places_part two (CoreTree.places_self y)
    · obtain ⟨w,mem,one⟩ := List.mem_flatMap.mp one
      exact CoreTree.places_part mem (ih w mem one)

theorem forall_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (mem : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨y,there,r⟩ := ih mem
      exact ⟨y,List.mem_cons_of_mem _ there,r⟩

theorem inside_nodes (table : Table g d) (here : p ∈ d.nodes) (r : Reached d p q) : q ∈ d.nodes :=
  arrived table here r

theorem edge_nodes (table : Table g d) (here : p ∈ d.nodes) (edge : q ∈ destinations d p) :
    q ∈ d.nodes :=
  arrived table here (.next .here edge)

theorem silent_reached (table : Table g d) (here : p ∈ d.nodes) (quiet : Silent p)
    (r : Reached d p q) : Silent q := by
  induction r with
  | here => exact quiet
  | next r edge ih => exact silent_below table (arrived table here r) ih _ edge

/-- Every part that names or holds an algorithm has a place in the tree. -/
theorem reached_place (table : Table g d) (here : p ∈ d.nodes) {x : Item} (twin : Twin g acc word p x)
    (r : Reached d p q) : ¬Silent q → ∃ y ∈ places x, Twin g acc word q y := by
  induction r with
  | here => exact fun _ => ⟨x,CoreTree.places_self x,twin⟩
  | @next p' q r edge ih =>
    intro loud
    have inside' := arrived table here r
    have loud' : ¬Silent p' := fun quiet => loud (silent_below table inside' quiet _ edge)
    obtain ⟨y,mem,twin'⟩ := ih loud'
    obtain ⟨z,below',twin''⟩ := forall_left (twin_below table inside' twin' loud') edge
    exact ⟨z,places_snoc mem below',twin''⟩

/-- No part of a finite tree leads back to itself. -/
theorem no_return (table : Table g d) {x : Item} : ∀ z ∈ places x, ∀ {p}, p ∈ d.nodes →
    Twin g acc word p z → ¬Silent p → ∀ c ∈ destinations d p, ¬Reached d c p := by
  induction x using CoreTree.grow with
  | step x ih =>
    intro z mem p here twin loud c edge back
    rw [CoreTree.places_eq] at mem
    rcases List.mem_cons.mp mem with rfl|mem
    · obtain ⟨y,below',twin'⟩ := forall_left (twin_below table here twin loud) edge
      obtain ⟨z',mem',twin''⟩ := reached_place table (edge_nodes table here edge) twin' back loud
      exact ih y below' z' mem' here twin'' loud c edge back
    · obtain ⟨y,below',mem⟩ := List.mem_flatMap.mp mem
      exact ih y below' z mem here twin loud c edge back

theorem reached_first (r : Reached d p q) : q = p ∨ ∃ c ∈ destinations d p, Reached d c q := by
  induction r with
  | here => exact .inl rfl
  | next _ edge ih =>
    rcases ih with rfl|⟨c,first,r⟩
    · exact .inr ⟨_,edge,.here⟩
    · exact .inr ⟨c,first,.next r edge⟩

theorem tour_grows (t : Tour d seen rest out) : ∃ ys, out = seen ++ ys := by
  induction t with
  | halt => exact ⟨[],by simp⟩
  | skip _ _ ih => exact ih
  | enter _ _ ih =>
    obtain ⟨ys,rfl⟩ := ih
    exact ⟨_,List.append_assoc _ _ _⟩

/-- An observation of single parts and the same observation of items. -/
structure Watch (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String)
    (d : Network) (look : preflight.Part → Option α) (see : Item → Option α) : Prop where
  agree : ∀ {p x}, p ∈ d.nodes → Twin g acc word p x → look p = see x
  quiet : ∀ {p}, Silent p → look p = none

/-- Everything that a part leads to was met before. -/
def Shut (d : Network) (seen : List preflight.Part) (p : preflight.Part) : Prop :=
  ∀ q, Reached d p q → ¬Silent q → q ∈ seen

/-- A part met before is either finished or stands above the present place. -/
def Kept (d : Network) (seen anc : List preflight.Part) : Prop :=
  ∀ p ∈ seen, p ∈ anc ∨ Shut d seen p

def Over (d : Network) (anc : List preflight.Part) (p : preflight.Part) : Prop :=
  ∀ q ∈ anc, ∃ c ∈ destinations d q, Reached d c p

theorem Shut.more (h : Shut d seen p) (zs : List preflight.Part) : Shut d (seen ++ zs) p :=
  fun q r loud => List.mem_append_left _ (h q r loud)

/-- What the tour has done after some of its next parts. -/
def Passed (d : Network) (look : preflight.Part → Option α) (seen anc ps rest out : List preflight.Part)
    (r : Option α) : Prop :=
  (r = none ∧ ∃ zs, Tour d (seen ++ zs) rest out ∧ Kept d (seen ++ zs) anc ∧
    (seen ++ zs).findSome? look = none ∧ ∀ p ∈ ps, Shut d (seen ++ zs) p) ∨
  ∃ a, r = some a ∧ out.findSome? look = some a

theorem silent_run (table : Table g d) {todo : List preflight.Part} (t : Tour d seen todo out) :
    ∀ {ps rest}, todo = ps ++ rest → (∀ p ∈ ps, Silent p ∧ p ∈ d.nodes) →
      ∃ zs, (∀ z ∈ zs, Silent z ∧ z ∈ d.nodes) ∧ Tour d (seen ++ zs) rest out := by
  induction t with
  | @halt seen =>
    intro ps rest eq _
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨[],by simp,by rw [List.append_nil]; exact .halt⟩
  | @skip p seen xs out mem t ih =>
    intro ps rest eq all
    cases ps with
    | nil =>
      cases eq
      exact ⟨[],by simp,by rw [List.append_nil]; exact .skip mem t⟩
    | cons p' ps =>
      cases eq
      exact ih rfl fun p mem => all p (List.mem_cons_of_mem _ mem)
  | @enter p seen xs out new t ih =>
    intro ps rest eq all
    cases ps with
    | nil =>
      cases eq
      exact ⟨[],by simp,by rw [List.append_nil]; exact .enter new t⟩
    | cons p' ps =>
      cases eq
      obtain ⟨quiet,here⟩ := all p List.mem_cons_self
      obtain ⟨zs,silent,t⟩ := ih (ps := destinations d p ++ ps) (rest := rest)
        (List.append_assoc _ _ _).symm (by
          intro q mem
          rcases List.mem_append.mp mem with mem|mem
          · exact ⟨silent_below table here quiet q mem,edge_nodes table here mem⟩
          · exact all q (List.mem_cons_of_mem _ mem))
      refine ⟨p::zs,?_,by simpa using t⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨quiet,here⟩
      · exact silent z mem

theorem list_tour {xs : List Item}
    (h : List.Forall₂ (fun p x => ∀ {seen anc rest out}, Tour d seen (p::rest) out →
      Kept d seen anc → Over d anc p → seen.findSome? look = none →
      Passed d look seen anc [p] rest out ((places x).findSome? see)) ps xs) :
    ∀ {seen anc rest out}, (∀ p ∈ ps, Over d anc p) → Tour d seen (ps ++ rest) out →
      Kept d seen anc → seen.findSome? look = none →
      Passed d look seen anc ps rest out ((xs.flatMap places).findSome? see) := by
  induction h with
  | nil =>
    intro seen anc rest out _ t kept none'
    refine .inl ⟨rfl,[],?_⟩
    rw [List.append_nil]
    exact ⟨t,kept,none',by simp⟩
  | cons first _ ih =>
    intro seen anc rest out over t kept none'
    rw [List.flatMap_cons,List.findSome?_append]
    rcases first t kept (over _ List.mem_cons_self) none' with ⟨eq,zs,t,kept,none',shut⟩|⟨a,eq,hit⟩
    · rw [eq,Option.none_or]
      rcases ih (fun p mem => over p (List.mem_cons_of_mem _ mem)) t kept none' with
        ⟨eq,ys,t,kept,none',shut'⟩|hit
      · refine .inl ⟨eq,zs ++ ys,?_⟩
        rw [←List.append_assoc]
        refine ⟨t,kept,none',?_⟩
        intro p mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact (shut _ List.mem_cons_self).more ys
        · exact shut' p mem
      · exact .inr hit
    · rw [eq]
      exact .inr ⟨a,rfl,hit⟩

theorem tree_tour (table : Table g d) (watch : Watch g acc word d look see) (x : Item) :
    ∀ {p}, p ∈ d.nodes → Twin g acc word p x → ∀ {seen anc rest out}, Tour d seen (p::rest) out →
      Kept d seen anc → Over d anc p → seen.findSome? look = none →
      Passed d look seen anc [p] rest out ((places x).findSome? see) := by
  induction x using CoreTree.grow with
  | step x ih =>
    intro p here twin seen anc rest out t kept over none'
    by_cases quiet : Silent p
    · have single : places x = [x] := by
        rw [CoreTree.places_eq]
        cases twin with
        | head | patterns => rfl
        | expr | rows | body | level => cases quiet
      obtain ⟨zs,silent,t⟩ := silent_run table t (ps := [p]) rfl (by simpa using ⟨quiet,here⟩)
      refine .inl ⟨?_,zs,t,?_,?_,?_⟩
      · rw [single]
        simp [←watch.agree here twin,watch.quiet quiet]
      · intro q mem
        rcases List.mem_append.mp mem with mem|mem
        · exact (kept q mem).imp_right fun h => h.more zs
        · obtain ⟨quiet',here'⟩ := silent q mem
          exact .inr fun r reach loud => (loud (silent_reached table here' quiet' reach)).elim
      · rw [List.findSome?_append,none',Option.none_or]
        exact List.findSome?_eq_none_iff.mpr fun z mem => watch.quiet (silent z mem).1
      · intro q mem r reach loud
        cases List.mem_singleton.mp mem
        exact (loud (silent_reached table here quiet reach)).elim
    cases t with
    | skip mem t =>
      have shut : Shut d seen p := by
        rcases kept p mem with above|shut
        · obtain ⟨c,edge,back⟩ := over p above
          exact (no_return table x (CoreTree.places_self x) here twin quiet c edge back).elim
        · exact shut
      refine .inl ⟨?_,[],?_⟩
      · refine List.findSome?_eq_none_iff.mpr fun y mem' => ?_
        obtain ⟨q,reach,there,twin'⟩ := places_twin table here twin y mem'
        rw [←watch.agree there twin']
        by_cases silent : Silent q
        · exact watch.quiet silent
        · exact List.findSome?_eq_none_iff.mp none' q (shut q reach silent)
      · rw [List.append_nil]
        refine ⟨t,kept,none',fun q mem => ?_⟩
        cases List.mem_singleton.mp mem
        exact shut
    | enter new t =>
      rw [CoreTree.places_eq,List.findSome?_cons]
      cases own : see x with
      | some a =>
        refine .inr ⟨a,rfl,?_⟩
        obtain ⟨ys,rfl⟩ := tour_grows t
        rw [List.findSome?_append,List.findSome?_append,none',Option.none_or]
        simp [watch.agree here twin,own]
      | none =>
        have pairs := twin_below table here twin quiet
        have steps : List.Forall₂ (fun p x => ∀ {seen anc rest out}, Tour d seen (p::rest) out →
            Kept d seen anc → Over d anc p → seen.findSome? look = none →
            Passed d look seen anc [p] rest out ((places x).findSome? see))
            (destinations d p) (CoreTree.parts x) := by
          refine (both_sides pairs (P := fun q => q ∈ destinations d p)
            (Q := fun y => y ∈ CoreTree.parts x) (fun _ => id) (fun _ => id)).imp ?_
          intro q y h seen anc rest out
          exact ih y h.2.2 (edge_nodes table here h.2.1) h.1
        have each := list_tour (look := look) (see := see) steps (anc := p::anc) (by
              intro c edge q mem
              rcases List.mem_cons.mp mem with rfl|mem
              · exact ⟨c,edge,.here⟩
              · obtain ⟨c',edge',reach⟩ := over q mem
                exact ⟨c',edge',.next reach edge⟩) t (by
              intro q mem
              rcases List.mem_append.mp mem with mem|mem
              · rcases kept q mem with above|shut
                · exact .inl (List.mem_cons_of_mem _ above)
                · exact .inr (shut.more _)
              · cases List.mem_singleton.mp mem
                exact .inl List.mem_cons_self) (by
              rw [List.findSome?_append,none',Option.none_or]
              simp [watch.agree here twin,own])
        rcases each with ⟨eq,zs,t,kept',none'',shut⟩|hit
        · have mine : Shut d (seen ++ [p] ++ zs) p := by
            intro q reach loud
            rcases reached_first reach with rfl|⟨c,edge,reach⟩
            · simp
            · exact shut c edge q reach loud
          refine .inl ⟨eq,p::zs,?_⟩
          rw [show seen ++ p::zs = seen ++ [p] ++ zs by simp]
          refine ⟨t,?_,none'',?_⟩
          · intro q mem
            rcases kept' q mem with above|shut
            · rcases List.mem_cons.mp above with rfl|above
              · exact .inr mine
              · exact .inl above
            · exact .inr shut
          · intro q mem
            cases List.mem_singleton.mp mem
            exact mine
        · exact .inr hit

/-- The first answer in the order of the pass is the first answer in the
order of the canonical tree. -/
theorem tour_first (table : Table g d) (watch : Watch g acc word d look see) {x : Item}
    (here : root ∈ d.nodes) (twin : Twin g acc word root x) (t : Tour d [] [root] out) :
    out.findSome? look = (places x).findSome? see := by
  rcases tree_tour table watch x here twin t (anc := []) (by intro _ mem; cases mem)
    (by intro _ mem; cases mem) rfl with ⟨eq,zs,t,_,none',_⟩|⟨a,eq,hit⟩
  · cases t
    rw [eq]
    exact none'
  · rw [eq,hit]

end RustM4.HostTree
