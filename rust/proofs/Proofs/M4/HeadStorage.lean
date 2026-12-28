import Relations.M4.HeadStorage
import Proofs.M4.Intern
import Proofs.M4.Written

/-! Initial head lowering. Every atom retains its source information.
The index of a list is relative to the document being imported. -/

namespace RustM4.Heads

open Aeneas.Std katlang_kernel RustM2 Words

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {p : raw.Pattern}
  {q : graph.Pattern} {x y : graph.Names} {slot : graph.Record}

theorem Corresponds.later (h : Corresponds r t d x slot p q) (e : Embeds x y) :
    Corresponds r t d y slot p q := by
  cases p <;> simp only [Corresponds] at h ⊢
  all_goals first | exact h | (obtain ⟨n,s,eq⟩ := h;exact ⟨n,e _ _ s,eq⟩)

theorem Placed.later {i j ps qs} (h : Placed r t d x i j ps qs) (e : Embeds x y) :
    Placed r t d y i j ps qs := by
  induction h with
  | nil => exact .nil
  | cons pos first _ ih => exact .cons pos (first.later e) ih

theorem atSite (r : lower.Region) (s : Option source.Span) :
    lower.Region.at r s = .ok (At r s) := by
  cases s <;> simp [lower.Region.at,lower.Region.locate,At]

theorem signature_at (r : lower.Region) (id : raw.Patterns)
    (fits : r.patterns.val + id.val ≤ Usize.max) :
    ∃ j, lower.Region.signature r id = .ok j ∧ j.val = r.patterns.val + id.val :=
  ⟨_,by simp [lower.Region.signature,lift],offset _ _ fits⟩

theorem pattern (words : Indexed x) (room : x.words.val.length < Usize.max)
    (valid : Present r t d p) :
    ∃ y q, lower.Region.pattern r p t d x = .ok (q,y) ∧ Indexed y ∧ Embeds x y ∧
      y.words.val.length ≤ x.words.val.length + 1 ∧ Corresponds r t d y .New p q := by
  cases p with
  | Bind b =>
    obtain ⟨n,u,get,write⟩ := part words room r (show Within t b.name from valid)
    let pair := attributes r b.binder
    refine ⟨u,located (.Bind (capture n pair.1 pair.2 false .New)) (At r (some b.name)),?_,
      write.index,write.old,write.size,?_⟩
    · cases eq : b.binder <;> simp [lower.Region.pattern,lower.Region.binding,eq,
        lower.Region.locate,get,atSite,pair,attributes,located,capture]
    · exact ⟨n,write.name,rfl⟩
  | Hole v =>
    obtain ⟨n,u,get,write⟩ := synthetic words room r.unit v false
    exact ⟨u,located (.Bind (capture n .Normal none true .New)) none,
      by simp [lower.Region.pattern,get,atSite,At,located,capture],
      write.index,write.old,write.size,n,write.name,rfl⟩
  | Number i neg s =>
    obtain ⟨m,read,range⟩ := valid
    obtain ⟨n,get,record⟩ := literal_record _ _ neg _ read range
    exact ⟨x,located (.Number n) (At r (some s)),by simp [lower.Region.pattern,get,atSite,located],
      words,Embeds.refl _,by omega,m,n,read,range,record,rfl⟩
  | Text u s =>
    obtain ⟨n,y,get,write⟩ := part words room r (show Within t u from valid)
    exact ⟨y,located (.Text n) (At r (some s)),by simp [lower.Region.pattern,get,atSite,located],
      write.index,write.old,write.size,n,write.name,rfl⟩
  | Boolean b s =>
    exact ⟨x,located (.Boolean b) (At r (some s)),by simp [lower.Region.pattern,atSite,located],
      words,Embeds.refl _,by omega,rfl⟩
  | List id s =>
    obtain ⟨j,get,pos⟩ := signature_at r id valid
    exact ⟨x,located (.List j) (At r s),by simp [lower.Region.pattern,get,atSite,located],
      words,Embeds.refl _,by omega,j,pos,rfl⟩
  | Sequence id s =>
    obtain ⟨j,get,pos⟩ := signature_at r id valid
    exact ⟨x,located (.Sequence j) (At r s),by simp [lower.Region.pattern,get,atSite,located],
      words,Embeds.refl _,by omega,j,pos,rfl⟩

theorem atoms {it : Iter raw.Pattern} {xs : List raw.Pattern} (tail : Rest it xs)
    (g : graph.Graph) (v : Vec graph.Pattern) (words : Indexed g.names)
    (room : g.names.words.val.length + xs.length ≤ Usize.max)
    (space : v.val.length + xs.length ≤ Usize.max)
    (valid : ∀ a ∈ xs, Present r t d a) :
    ∃ y w qs, lower.Region.pattern_list_loop it r t d g v = .ok ({g with names := y},w) ∧
      Indexed y ∧ Embeds g.names y ∧ y.words.val.length ≤ g.names.words.val.length + xs.length ∧
      w.val = v.val ++ qs ∧ List.Forall₂ (Corresponds r t d y .New) xs qs := by
  induction xs generalizing it g v with
  | nil =>
    rw [lower.Region.pattern_list_loop,exhausted tail,bind_ok]
    exact ⟨_,v,[],rfl,words,Embeds.refl _,by simp,by simp,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,next,rest⟩ := more tail
    simp only [List.length_cons] at room space
    obtain ⟨y,q,get,ok,ext,len,atom⟩ := pattern words (by omega) (valid p (by simp))
    obtain ⟨a,push,eq⟩ := RustM2.push v q (by omega)
    obtain ⟨z,w,qs,run,index,e,size,same,agree⟩ :=
      ih rest {g with names := y} a ok (by simp;omega) (by simp [eq];omega)
        (fun _ m => valid _ (List.mem_cons_of_mem _ m))
    change z.words.val.length ≤ y.words.val.length + ps.length at size
    rw [lower.Region.pattern_list_loop,next]
    exact ⟨z,w,q::qs,by simp [get,push,run],index,ext.trans e,by simp;omega,
      by simp [same,eq],.cons (atom.later e) agree⟩

end RustM4.Heads
