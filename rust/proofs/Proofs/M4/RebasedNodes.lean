import Proofs.M4.Rebase

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2 Words

theorem pairAt {α β : Type} {rel : α → β → Prop} {xs ys}
    (pairs : List.Forall₂ rel xs ys) (i : Nat) (x : α) (get : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ rel x y := by
  induction pairs generalizing i with
  | nil => simp at get
  | cons first _ ih =>
    cases i with
    | zero =>
      simp at get
      subst x
      exact ⟨_,rfl,first⟩
    | succ i => exact ih i get

theorem sectionOf {α β : Type} {rel : α → β → Prop} {xs ys} {b : Usize}
    (pairs : List.Forall₂ rel xs ys) {before out : List β}
    (base : b.val = before.length) (eq : out = before ++ ys) : Section b xs out rel := by
  intro i x read
  obtain ⟨y,get,rep⟩ := pairAt pairs _ _ read
  refine ⟨y,?_,rep⟩
  rw [eq,base,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact get

theorem Section.map {α β : Type} {p q : α → β → Prop} {xs ys b}
    (s : Section b xs ys p) (e : ∀ a z, p a z → q a z) : Section b xs ys q := by
  intro i x get
  obtain ⟨y,read,rel⟩ := s i x get
  exact ⟨y,read,e x y rel⟩

abbrev storeNodes (r : lower.Region) (t : Slice U16) (d : raw.Document)
    (it : Iter raw.Expr) (x : graph.Names) (v : Vec graph.Expression) :=
  lower.append_loop0 it t d.tokens d.numbers d.tree.nodes d.tree.bundles d.tree.links
    d.tree.bodies d.tree.patterns d.tree.groups d.root d.diagnostics d.first_reserved d.height
    x v r.unit r.nodes r.bodies r.bundles r.patterns r.chains

variable {r : lower.Region} {t : Slice U16} {d : raw.Document}

theorem nodes {it : Iter raw.Expr} {xs : List raw.Expr} (tail : Rest it xs)
    (x : graph.Names) (v : Vec graph.Expression) (index : Indexed x)
    (names : x.words.val.length + xs.length ≤ Usize.max)
    (space : v.val.length + xs.length ≤ Usize.max)
    (ready : ∀ e ∈ xs, Fits r t d e.form) :
    ∃ y w qs, storeNodes r t d it x v = .ok (y,w) ∧ Indexed y ∧ Embeds x y ∧
      y.words.val.length ≤ x.words.val.length + xs.length ∧
      w.val = v.val ++ qs ∧ List.Forall₂ (Node r t d y) xs qs := by
  induction xs generalizing it x v with
  | nil =>
    rw [storeNodes,lower.append_loop0,exhausted tail,bind_ok]
    exact ⟨x,v,[],rfl,index,Embeds.refl _,by simp,by simp,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at names space
    obtain ⟨y,k,read,ok,e,bound,form⟩ := term index (by omega) (ready p (by simp))
    let entry : graph.Expression := ⟨k,Heads.At r p.span,Heads.At r p.written⟩
    obtain ⟨a,push,eq⟩ := RustM2.push v entry (by omega)
    obtain ⟨z,w,qs,run,good,ext,size,final,pairs⟩ :=
      ih rest y a ok (by omega) (by simp [eq];omega)
        (fun _ m => ready _ (List.mem_cons_of_mem _ m))
    refine ⟨z,w,entry::qs,?_,good,e.trans ext,by simp;omega,by simp [final,eq],
      .cons ⟨form.later ext,rfl,rfl⟩ pairs⟩
    unfold storeNodes at run ⊢
    rw [lower.append_loop0,get,bind_ok]
    simp [read,Heads.atSite]
    exact (by rw [push,bind_ok,run])

end RustM4.Lowering
