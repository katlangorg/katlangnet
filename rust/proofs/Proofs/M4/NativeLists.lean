import Proofs.M4.NativeSlot
import Proofs.M4.NativePreserved
import Proofs.M4.Rebase

/-! The argument vector built before registration. A later interning
step preserves every earlier argument even when the new bytes are a
duplicate of a spelling from another signature. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering RustM2

variable {base g h : graph.Graph} {n k : Nat}

theorem Ready.extend (s : Ready base g k) (t : Ready g h n) : Ready base h n := by
  obtain ⟨a,b,c,d,e,f,u,v⟩ := s.holds
  obtain ⟨i,j,l,m,o,p,x,y⟩ := t.holds
  exact ⟨t.room,⟨a.trans i,b.trans j,c.trans l,d.trans m,e.trans o,f.trans p,u.trans x,
    y.trans v⟩,s.length.trans t.length⟩

def bytes (t : Slice U8) := t.val.map core.convert.num.FromU16U8.from

def initialMode : graph.Contract → graph.Mode
  | .Loop => .Meta
  | _ => .Normal

def optional (skip : Bool) (t : Slice U8) (m : graph.Mode) : List Argument :=
  if skip then [] else [(bytes t,m)]

def inputs (k : graph.Contract) (a b c : Slice U8) :=
  optional (decide (a.length = 0)) a (initialMode k) ++
  optional (decide (b.length = 0)) b .Normal ++
  optional (decide (c.length = 0)) c .Normal

theorem Ready.named (s : Ready base g (1+n)) (text : Slice U8) :
    ∃ i names, graph.Names.ascii g.names text = .ok (i,names) ∧
      Ready base {g with names} n ∧ Words.Inserted g.names names i (.text (bytes text)) := by
  obtain ⟨i,names,call,placed⟩ := Words.ascii s.room.indexed
    (by have := s.room.space.words;omega) text
  exact ⟨i,names,call,s.word placed,placed⟩

theorem appendParameter {args : List Argument} {ps : List graph.Pattern}
    {key spelling} (mode : graph.Mode)
    (raw : List.Forall₂ (Formal g) args ps)
    (emb : Words.Embeds g.names h.names)
    (last : Words.Spells h.names key (.text spelling)) :
    List.Forall₂ (Formal h) (args ++ [(spelling,mode)])
      (ps ++ [⟨.Bind ⟨.New,none,key,mode,none,false,0#usize⟩,none,none⟩]) := by
  induction raw with
  | nil => exact .cons ⟨key,last,rfl⟩ .nil
  | cons first _ ih => exact .cons (first.later emb) ih

end RustM4.SourceImage.Allocation
