import Proofs.M4.DottedSubmission

/-! The ordinal constraints of the two caller scripts. The counters refer to
the separate arenas. In particular a declaration contributes a member even
when several declarations point at the same child. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

structure Size where
  count : Nat
  depth : Nat
  uses : Nat
  domain : Family count depth uses

namespace Size

variable (z : Size)

def levels := z.depth - 1
def top := 3 + z.count + z.levels
def terms := 2 + 3*z.count
def words := 4 + 2*z.count + z.uses
def linkCount : Nat :=
  Nat.add (Nat.add (z.count + (if z.depth = 0 then 0 else 1)) (2*z.levels)) (2 + z.uses)
def height (i : Nat) : Nat := 5 + (i + 1 - (2 + z.count) : Nat)

theorem limits : z.count ≤ 7000 ∧ z.levels ≤ 289 ∧ z.uses ≤ 7000 := by
  have h := z.domain
  unfold Family at h
  unfold levels
  omega

theorem topHeight : z.height z.top ≤ 296 := by
  have := z.limits
  unfold height top
  omega

end Size

variable {z : Size}

/-- The ordinal of every non-block expression determines its possible
operands. These positions are also the alias targets and dot receivers. -/
inductive NodeAt (z : Size) : Nat → graph.Term → Prop where
  | literal : NodeAt z 0 (.Boolean true)
  | readZ {k : graph.Name} : k.val = 1 → NodeAt z 1 (.Read k)
  | receiver {i : Nat} {k : graph.Name} : i < z.count → k.val = 4 + 2*i →
      NodeAt z (2 + 3*i) (.Read k)
  | fallback {i : Nat} {k : graph.Name} : i < z.count → k.val = 0 →
      NodeAt z (3 + 3*i) (.Read k)
  | dot {i : Nat} {r m f : Usize} : i < z.count → r.val = 2 + 3*i → m.val = 0 →
      f.val = 3 + 3*i → NodeAt z (4 + 3*i) (.Dot r m none none f)
  | block {j : graph.Instance} : j.val = z.top → NodeAt z z.terms (.Block j)

def AliasAt (z : Size) (i t : Nat) : Prop :=
  (i = 1 ∧ t = 1) ∨ ∃ k < z.count, i = 2 + k ∧ t = 4 + 3*k

def Link (z : Size) (i : Nat) (x : Nat × Nat) : Prop :=
  0 < x.1 ∧ x.1 < z.words ∧ (x.1 = 1 → x.2 = 0) ∧ x.2 ≤ z.top ∧ x.2 < i ∧
  z.height x.2 < z.height i ∧ ∀ k < z.count, x.1 ≠ 4 + 2*k

def width (z : Size) (i : Nat) :=
  if i < 2 + z.count then 0 else if i = 2 + z.count then z.count + 1
  else if i = z.top then 2 + z.uses else 2

structure Group (z : Size) (i : Nat) (xs : List (Nat × Nat)) : Prop where
  unique : (xs.map Prod.fst).Nodup
  bound : xs.length ≤ width z i
  links : ∀ x ∈ xs, Link z i x

theorem Group.empty (z : Size) (i : Nat) : Group z i [] := ⟨.nil,Nat.zero_le _,by simp⟩

structure Mark where
  nodes : Nat
  bodies : Nat
  members : Nat
  rows : Bool

def initial : Mark := ⟨0,0,0,false⟩

def ready (z : Size) (block : Bool) : Mark :=
  ⟨z.terms + (if block then 1 else 0), z.top + 1, z.linkCount, true⟩

/-- A position in the script constrains the contents of the next slot,
independently of any builder call or admission outcome. -/
inductive Slot (z : Size) (m : Mark) : Write → Mark → Prop where
  | name (s) : Slot z m (.word s) m
  | expr {w} :
      (∀ (e : host.Expr) (k : graph.Chain), matchesWrite w (.expression e none) →
        NodeAt z m.nodes (written k e)) →
      (∀ q, matchesWrite w q → ∃ e, q = .expression e none) →
      Slot z m w {m with nodes := m.nodes + 1}
  | rows : m.rows = false → Slot z m .rows {m with rows := true}
  | user {id out xs} : id = m.bodies + 1 → out ≤ 1 → Group z m.bodies xs →
      Slot z m (.user id out xs) {m with bodies := m.bodies + 1, members := m.members + xs.length}
  | ref {id t} : id = m.bodies + 1 → AliasAt z m.bodies t →
      Slot z m (.alias id t) {m with bodies := m.bodies + 1}

inductive Script (z : Size) : List Write → Mark → Prop where
  | begin : Script z [] initial
  | add {ws m w n} : Script z ws m → Slot z m w n → Script z (ws ++ [w]) n

namespace Script

variable {ws : List Write} {m : Mark}

theorem read (h : Script z ws m) (key : Nat)
    (ok : ∀ k : graph.Name, k.val = key → NodeAt z m.nodes (.Read k)) :
    Script z (ws ++ [.read key]) {m with nodes := m.nodes + 1} := by
  refine h.add (.expr ?_ ?_)
  · intro e k a
    unfold matchesWrite at a
    split at a <;> try contradiction
    rename_i h₁ h₂
    cases h₁
    cases h₂
    exact ok _ a
  intro q a
  unfold matchesWrite at a
  split at a <;> try contradiction
  exact ⟨_,rfl⟩

theorem start (z : Size) :
    Script z [.word "M",.word "Z",.word "Q",.word "Inside",.literal,.rows,.user 1 1 [],
      .read 1,.alias 2 1] ⟨2,2,0,true⟩ := by
  have h : Script z [.word "M",.word "Z",.word "Q",.word "Inside"] initial :=
    ((((Script.begin.add (.name "M")).add (.name "Z")).add (.name "Q")).add (.name "Inside"))
  have h' : Script z [.word "M",.word "Z",.word "Q",.word "Inside",.literal] ⟨1,0,0,false⟩ := by
    refine h.add (.expr (w := .literal) ?_ ?_)
    · intro e k a
      unfold matchesWrite at a
      split at a <;> try contradiction
      rename_i eq
      cases eq
      exact .literal
    intro q a
    unfold matchesWrite at a
    split at a <;> try contradiction
    exact ⟨_,rfl⟩
  have a := (h'.add (.rows rfl)).add (.user (id := 1) (out := 1) (xs := []) rfl le_rfl
    (Group.empty _ _))
  exact (a.read 1 (fun _ eq => .readZ eq)).add (.ref (id := 2) (t := 1) rfl (.inl ⟨rfl,rfl⟩))

def base : List Write :=
  [.word "M",.word "Z",.word "Q",.word "Inside",.literal,.rows,.user 1 1 [],.read 1,.alias 2 1]

theorem groups (k : Nat) (le : k ≤ z.count) :
    Script z (base ++ (List.range k).flatMap heads) ⟨2 + 3*k, 2 + k, 0, true⟩ := by
  induction k with
  | zero => exact start z
  | succ k ih =>
    have prev := (ih (by omega)).add (.name ("X" ++ toString k))
    have rx := prev.read (4 + 2*k) (fun _ eq => .receiver le eq)
    have fb := rx.read 0 (fun _ eq => by
      change NodeAt z (2 + 3*k + 1) _
      rw [show 2 + 3*k + 1 = 3 + 3*k by omega]
      exact .fallback le eq)
    have dot : Slot z ⟨2 + 3*k + 1 + 1,2+k,0,true⟩ (.dot (2 + 3*k) (3 + 3*k))
        ⟨2 + 3*k + 1 + 1 + 1,2+k,0,true⟩ := by
      refine .expr ?_ ?_
      · intro e n a
        unfold matchesWrite at a
        split at a <;> try contradiction
        rename_i h₁ h₂
        cases h₁
        cases h₂
        change NodeAt z (2 + 3*k + 1 + 1) _
        rw [show 2 + 3*k + 1 + 1 = 4 + 3*k by omega]
        exact .dot le a.1 a.2.1 a.2.2
      intro q a
      unfold matchesWrite at a
      split at a <;> try contradiction
      exact ⟨_,rfl⟩
    have result := ((fb.add dot).add (.name ("A" ++ toString k))).add
      (.ref (id := 3+k) (t := 4+3*k) (by change 3+k = 2+k+1; omega) (.inr ⟨k,le,rfl,rfl⟩))
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [show 2 + 3*(k+1) = 2 + 3*k + 1 + 1 + 1 by omega]
    simpa only [heads,List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc] using result

def inner (z : Size) := (List.range z.count).map (fun i => (5 + 2*i, 2 + i)) ++
  (if z.depth = 0 then [] else [(1,0)])

def layer (z : Size) (i : Nat) := Write.user (4 + z.count + i) 0 [(1,0),(3,2 + z.count + i)]

def outer (z : Size) : List (Nat × Nat) := [(1,0),(2,1)] ++
  (List.range z.uses).map (fun i => (Nat.add (4 + 2*z.count) i, 2 + z.count + z.levels))

theorem inside (z : Size) : Group z (2 + z.count) (inner z) := by
  constructor
  · have one : ((List.range z.count).map (fun i => 5 + 2*i)).Nodup :=
      List.nodup_range.map (by intro i j eq; dsimp at eq; omega)
    simp only [inner,List.map_append,List.map_map,Function.comp_def]
    split
    · simpa using one
    rw [List.nodup_append]
    refine ⟨one,by simp,?_⟩
    rintro x h _ h' rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp at h'; omega
  · simp only [inner,width,List.length_append,List.length_map,List.length_range]
    split_ifs <;> simp <;> omega
  intro x mem
  unfold Link Size.top Size.words Size.height
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨i,h,rfl⟩ := List.mem_map.mp left
    have := List.mem_range.mp h
    dsimp; (refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega)
  split at right
  · cases right
  obtain rfl := List.mem_singleton.mp right
  dsimp; (refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega)

theorem wrapping (z : Size) (i : Nat) (lt : i < z.levels) :
    Group z (3 + z.count + i) [(1,0),(3,2 + z.count + i)] := by
  refine ⟨by simp,?_,?_⟩
  · have high : ¬3 + z.count + i < 2 + z.count := by omega
    have ne : 3 + z.count + i ≠ 2 + z.count := by omega
    have early : 3 + z.count + i ≠ z.top := by unfold Size.top; omega
    simp [width,high,ne,early]
  intro x h
  simp at h
  rcases h with rfl|rfl <;> unfold Link Size.top Size.words Size.height <;> dsimp <;>
    (refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega)

theorem outside (z : Size) : Group z z.top (outer z) := by
  constructor
  · have one : ((List.range z.uses).map (fun i => Nat.add (4 + 2*z.count) i)).Nodup :=
      List.nodup_range.map (by intro i j eq; dsimp at eq; omega)
    simp only [outer,List.map_append,List.map_map,Function.comp_def,List.nodup_append]
    refine ⟨by decide,one,?_⟩
    rintro x h _ h' rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h'
    simp at h; omega
  · simp only [outer,width,Size.top,List.length_append,List.length_map,List.length_range,
      List.length_cons,List.length_nil]
    split_ifs <;> omega
  intro x mem
  unfold Link Size.top Size.words Size.height
  rcases List.mem_append.mp mem with left|right
  · simp at left
    rcases left with rfl|rfl <;> dsimp <;> (refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega)
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp right
  have := List.mem_range.mp h
  dsimp; (refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega)

def through (z : Size) :=
  base ++ (List.range z.count).flatMap heads ++ [.user (3 + z.count) 0 (inner z)]

theorem layers (z : Size) (n : Nat) (le : n ≤ z.levels) :
    Script z (through z ++ (List.range n).map (layer z))
      ⟨z.terms,3 + z.count + n,(inner z).length + 2*n,true⟩ := by
  induction n with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.append_nil,Nat.mul_zero,Nat.add_zero,through]
    have h := (groups z.count (z := z) le_rfl).add
      (.user (id := 3+z.count) (out := 0) (by change 3+z.count = 2+z.count+1; omega)
        (by decide) (inside z))
    simpa only [Nat.zero_add,show 2 + z.count + 1 = 3 + z.count by omega,Size.terms] using h
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,←List.append_assoc]
    have h := (ih (by omega)).add (.user (id := 4 + z.count + n) (out := 0)
      (by change 4 + z.count + n = 3 + z.count + n + 1; omega) (by decide) (wrapping z n le))
    simpa only [layer,List.length_cons,List.length_nil,Nat.mul_succ,←Nat.add_assoc] using h

theorem moreNames (h : Script z ws m) (n : Nat) :
    Script z (ws ++ (List.range n).map (fun i => .word ("H" ++ toString i))) m := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,←List.append_assoc]
    exact ih.add (.name _)

theorem complete (z : Size) (block : Bool) :
    Script z (Dotted.requests z.count z.depth z.uses block) (ready z block) := by
  have prev := (layers z z.levels le_rfl).moreNames z.uses
  have h := prev.add (.user (id := 2 + z.count + z.levels + 2) (out := 0)
    (by change 2 + z.count + z.levels + 2 = 3 + z.count + z.levels + 1; omega)
    (by decide) (outside z))
  have link : (inner z).length + 2*z.levels + (outer z).length = z.linkCount := by
    simp only [inner,outer,List.length_append,List.length_map,List.length_range,
      List.length_cons,List.length_nil,Size.linkCount]
    split <;> simp
  rw [link] at h
  have top : 2 + z.count + z.levels + 1 = z.top := by unfold Size.top; omega
  cases block
  · simp only [Dotted.requests,Bool.false_eq_true,↓reduceIte,List.append_nil]
    exact h
  have last : Slot z ⟨z.terms,z.top + 1,z.linkCount,true⟩ (.block (2 + z.count + z.levels + 1))
      (ready z true) := by
    refine .expr ?_ ?_
    · intro e k a
      unfold matchesWrite at a
      split at a <;> try contradiction
      rename_i h₁ h₂
      cases h₁
      cases h₂
      exact .block (a.trans top)
    intro q a
    unfold matchesWrite at a
    split at a <;> try contradiction
    exact ⟨_,rfl⟩
  exact h.add last

end Script

end RustM4.HostRules.DottedAdmission
