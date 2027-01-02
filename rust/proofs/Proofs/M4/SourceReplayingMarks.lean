import Proofs.M4.SourceReplayingSifted
import Generated.KatlangKernel

/-! The key of a list. Each entry gives its kind, its declaration and, for a
name, its entry. Two lists with one key open the same groups, so their walks
have one length. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {ps qs xs ys : List graph.Pattern} {us vs zs : List Usize} {p : graph.Pattern}
  {k : catalog.Key}

/-- Two lists open the same groups at the same places. -/
def Alike (ps qs : List graph.Pattern) : Prop := List.Forall₂ (fun p q => Patterns.child p = Patterns.child q) ps qs

theorem Alike.refl : ∀ ps : List graph.Pattern, Alike ps ps
  | [] => .nil
  | _ :: ps => .cons rfl (Alike.refl ps)

theorem Alike.twins (h : List.Forall₂ Twin ps qs) : Alike ps qs := h.imp fun _ _ t => t.1

theorem Alike.size (h : Alike ps qs) : ps.length = qs.length := h.length_eq

/-- Lists that open the same groups have walks of one length. -/
theorem Alike.walk (e : Patterns.Expansion g ps xs) : ∀ {qs ys}, Alike ps qs → Patterns.Expansion g qs ys →
    xs.length = ys.length := by
  induction e with
  | empty => intro qs ys same f; cases same; cases f; rfl
  | node here one _ _ ih =>
    intro qs ys same f
    cases same with
    | cons eq rest =>
      cases f with
      | node there two after =>
        rw [← eq] at there
        have content : ∀ {d : Option graph.Patterns} {us vs}, Patterns.Contents g d us → Patterns.Contents g d vs →
            us = vs := by
          intro d us vs a b
          cases d with
          | none => exact a.trans b.symm
          | some d =>
            obtain ⟨v,read,rfl⟩ := a
            obtain ⟨w,again,rfl⟩ := b
            cases Option.some.inj (read.symm.trans again)
            rfl
        cases content here there
        have below := Patterns.Expansion.unique one two
        have last := ih rest after
        simp only [List.length_cons,List.length_append,below,last]

/-- The symbols of one entry. Kinds from four to six open a group. -/
def Code (p : graph.Pattern) (m : List Usize) : Prop :=
  (∃ k d y, m = [k,d,y] ∧ Patterns.child p = some d ∧ 4 ≤ k.val ∧ k.val ≤ 6) ∨
  (∃ k x y, m = [k,x,y] ∧ Patterns.child p = none ∧ k.val = 8) ∨
  (∃ k x y e, m = [k,x,y,e] ∧ Patterns.child p = none ∧ (k.val ≤ 3 ∨ k.val = 7))

/-- The symbols of a list, entry by entry. -/
def Coded : List graph.Pattern → List Usize → Prop
  | [], zs => zs = []
  | p :: ps, zs => ∃ m rest, Code p m ∧ Coded ps rest ∧ zs = m ++ rest

theorem Coded.append : ∀ {ps : List graph.Pattern} {zs : List Usize}, Coded ps zs → Code p us → Coded (ps ++ [p]) (zs ++ us)
  | [], _, h, c => ⟨us,[],c,rfl,by rw [show _ = _ from h]; simp⟩
  | _ :: _, _, ⟨m,rest,one,tail,eq⟩, c => ⟨m,rest ++ us,one,Coded.append tail c,by rw [eq,List.append_assoc]⟩

/-- A key has one reading. -/
theorem Coded.same : ∀ {ps qs : List graph.Pattern} {zs : List Usize}, Coded ps zs → Coded qs zs → Alike ps qs
  | [], [], _, _, _ => .nil
  | [], q :: qs, zs, a, ⟨m,rest,one,_,eq⟩ => by
    rw [show zs = [] from a] at eq
    rcases one with ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩ <;> cases eq
  | p :: ps, [], zs, ⟨m,rest,one,_,eq⟩, b => by
    rw [show zs = [] from b] at eq
    rcases one with ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩ <;> cases eq
  | p :: ps, q :: qs, zs, ⟨m,rest,one,tail,eq⟩, ⟨n,last,two,more,same⟩ => by
    rw [eq] at same
    rcases one with ⟨k,d,y,rfl,down,low,high⟩ | ⟨k,d,y,rfl,down,low⟩ | ⟨k,d,y,e,rfl,down,low⟩ <;>
      rcases two with ⟨j,c,z,rfl,down',low',high'⟩ | ⟨j,c,z,rfl,down',low'⟩ | ⟨j,c,z,f,rfl,down',low'⟩ <;>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at same
    all_goals obtain ⟨rfl,rest'⟩ := same
    all_goals first
      | omega
      | (obtain ⟨rfl,_,rfl⟩ := rest'; exact .cons (down.trans down'.symm) (Coded.same tail more))
      | (obtain ⟨_,_,_,rfl⟩ := rest'; exact .cons (down.trans down'.symm) (Coded.same tail more))

theorem Code.size {m : List Usize} (h : Code p m) : m.length ≤ 4 := by
  rcases h with ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩ <;> simp

/-- The kind, the declaring list and the place of an entry. -/
theorem declaration_runs (p : graph.Pattern) (l : graph.Patterns) (i : Usize) :
    katlang_kernel.signature.lists.declaration p (l,i) ⦃ k x _y =>
      match p.kind with
      | .Bind _ => k.val ≤ 3 ∨ k.val = 7
      | .Sequence d | .List d | .Unpack d => x = d ∧ 4 ≤ k.val ∧ k.val ≤ 6
      | _ => k.val = 8 ⦄ := by
  unfold katlang_kernel.signature.lists.declaration
  cases kind : p.kind
  case Bind b =>
    dsimp only
    cases b.record <;> first | exact returns rfl (.inl (by decide)) | exact returns rfl (.inr (by decide))
  all_goals first | exact returns rfl ⟨rfl,by decide,by decide⟩ | exact returns rfl rfl

/-- An entry is written behind the earlier ones. -/
theorem mark_runs (p : graph.Pattern) (l : graph.Patterns) (i : Usize) (k : catalog.Key)
    (room : k.symbols.val.length + 4 ≤ Usize.max) :
    katlang_kernel.signature.lists.mark p (l,i) k ⦃ u => ∃ m, Code p m ∧ u.symbols.val = k.symbols.val ++ m ⦄ := by
  unfold katlang_kernel.signature.lists.mark katlang_kernel.signature.lists.declare
  refine via (fun u : catalog.Key => ∃ a b c, u.symbols.val = k.symbols.val ++ [a,b,c] ∧
    match p.kind with
    | .Bind _ => a.val ≤ 3 ∨ a.val = 7
    | .Sequence d | .List d | .Unpack d => b = d ∧ 4 ≤ a.val ∧ a.val ≤ 6
    | _ => a.val = 8) ?_ ?_
  · refine WP.spec_bind (declaration_runs p l i) ?_
    rintro ⟨a,b,c⟩ sort
    simp only [uncurry_apply_pair] at sort ⊢
    obtain ⟨v1,run1,eq1⟩ := RustM2.push k.symbols a (by omega)
    rw [run1,bind_ok]
    obtain ⟨v2,run2,eq2⟩ := RustM2.push v1 b (by rw [eq1]; simp; omega)
    rw [run2,bind_ok]
    obtain ⟨v3,run3,eq3⟩ := RustM2.push v2 c (by rw [eq2,eq1]; simp; omega)
    rw [run3,bind_ok]
    exact returns rfl ⟨a,b,c,by rw [eq3,eq2,eq1]; simp,sort⟩
  rintro u ⟨a,b,c,eq,sort⟩
  cases kind : p.kind
  case Bind y =>
    simp only [kind] at sort ⊢
    obtain ⟨v,run,same⟩ := RustM2.push u.symbols y.entry (by rw [eq]; simp; omega)
    rw [run,bind_ok]
    exact returns rfl ⟨[a,b,c,y.entry],.inr (.inr ⟨a,b,c,_,rfl,by simp [Patterns.child,kind],sort⟩),by
      rw [same,eq]; simp⟩
  case Sequence d | List d | Unpack d =>
    simp only [kind] at sort ⊢
    obtain ⟨rfl,low,high⟩ := sort
    exact returns rfl ⟨[a,b,c],.inl ⟨a,b,c,rfl,by simp [Patterns.child,kind],low,high⟩,eq⟩
  all_goals
    simp only [kind] at sort ⊢
    exact returns rfl ⟨[a,b,c],.inr (.inl ⟨a,b,c,rfl,by simp [Patterns.child,kind],sort⟩),eq⟩

end RustM4.Configured.SourceReplaying
