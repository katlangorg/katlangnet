import Proofs.M4.HostField

/-! The rules of the last host admission stage leave no choice. A
submission has at most one verdict. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {keep : graph.Instance → Bool} {i : graph.Instance} {p : Path}
  {n : Option graph.Name}

theorem spine_same {t h h' : graph.Node} {ns ns' : List graph.Name} (one : Spine g t h ns)
    (two : Spine g t h' ns') : h = h' ∧ ns = ns' := by
  induction one generalizing h' ns' with
  | head get stop =>
    cases two with
    | head => exact ⟨rfl,rfl⟩
    | dot get' shape _ =>
      rw [get] at get'
      cases get'
      exact (stop _ _ _ _ shape).elim
  | dot get shape _ ih =>
    cases two with
    | head get' stop =>
      rw [get] at get'
      cases get'
      exact (stop _ _ _ _ shape).elim
    | dot get' shape' rest =>
      rw [get] at get'
      cases get'
      rw [shape] at shape'
      cases shape'
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem denotes_same {t : graph.Node} {x y : Option Place} (one : Denotes g keep p t x)
    (two : Denotes g keep p t y) : x = y := by
  cases one with
  | path spine get =>
    cases two with
    | path spine' get' =>
      obtain ⟨rfl,rfl⟩ := spine_same spine spine'
      rw [get] at get'
      cases get'
      rfl

theorem chain_same {seen : List Place} {last : Option graph.Node} {x : Option Place}
    {a b : Option graph.Node} (one : Chain g keep seen last x a) (two : Chain g keep seen last x b) :
    a = b := by
  induction one generalizing b with
  | left => cases two; rfl
  | ends stop =>
    cases two with
    | ends => rfl
    | back tar => rw [stop] at tar; cases tar
    | hop tar => rw [stop] at tar; cases tar
  | back tar mem =>
    cases two with
    | ends stop => rw [stop] at tar; cases tar
    | back => rfl
    | hop _ fresh => exact (fresh mem).elim
  | hop tar fresh next _ ih =>
    cases two with
    | ends stop => rw [stop] at tar; cases tar
    | back _ mem => exact (fresh mem).elim
    | hop tar' _ next' rest =>
      rw [tar] at tar'
      cases tar'
      cases denotes_same next next'
      exact ih rest

theorem names_same {a : graph.Algorithm} {xs ys : List graph.Name} (one : Names g a xs)
    (two : Names g a ys) : xs = ys := by
  unfold Names at one two
  generalize a.properties.val = ms at one two
  induction one generalizing ys with
  | nil => cases two; rfl
  | cons first _ ih =>
    cases two with
    | cons second rest =>
      obtain ⟨v,get,rfl⟩ := first
      obtain ⟨v',get',rfl⟩ := second
      rw [get] at get'
      cases get'
      rw [ih rest]

theorem rows_same {k l : Usize} (one : Rows g i k) (two : Rows g i l) : k = l := by
  cases one with
  | «alias» has one =>
    cases two with
    | «alias» _ two => exact eqval.mpr (one.trans two.symm)
    | written _ none => exact (has none).elim
  | written stored none get size =>
    cases two with
    | «alias» has => exact (has none).elim
    | written stored' _ get' size' =>
      rw [stored] at stored'
      cases stored'
      rw [get] at get'
      cases get'
      exact eqval.mpr (size.trans size'.symm)

theorem read_same {arm : graph.Arm} {c c' : Clause} (one : Read g arm c) (two : Read g arm c') :
    c = c' := by
  obtain ⟨⟨xs,get,eq⟩,forest,arity,rows⟩ := one
  obtain ⟨⟨xs',get',eq'⟩,forest',arity',rows'⟩ := two
  rw [get] at get'
  cases get'
  obtain ⟨items,shape,a,r⟩ := c
  obtain ⟨items',shape',a',r'⟩ := c'
  simp only at eq eq' forest forest' arity arity' rows rows'
  subst eq
  subst eq'
  cases HeadRules.unique forest forest'
  cases rows_same rows rows'
  cases eqval.mpr (arity.trans arity'.symm)
  rfl

theorem reads_same {arms : List graph.Arm} {cs cs' : List Clause}
    (one : List.Forall₂ (Read g) arms cs) (two : List.Forall₂ (Read g) arms cs') : cs = cs' := by
  induction one generalizing cs' with
  | nil => cases two; rfl
  | cons first _ ih =>
    cases two with
    | cons second rest => rw [read_same first second,ih rest]

theorem breaks_same {a b : Option admission.Verdict} (one : Breaks g keep i p n a)
    (two : Breaks g keep i p n b) : a = b := by
  have no {t : graph.Node} {x : graph.Algorithm} (stored : body g i = some x)
      (tar : target g i = some t) : ∃ r f, x.kind = .Alias t r f := by
    rw [target,stored,Option.bind_some] at tar
    cases kind : x.kind <;> simp only [kind,reduceCtorEq,Option.some.injEq] at tar
    subst tar
    exact ⟨_,_,rfl⟩
  cases one with
  | ordinary stored kind get unfold row =>
    cases two with
    | ordinary stored' kind' get' unfold' row' =>
      rw [stored] at stored'
      cases stored'
      rw [kind] at kind'
      cases kind'
      rw [get] at get'
      cases get'
      rw [row] at row'
      cases row'
      rw [HeadRules.unique unfold unfold']
    | family stored' kind' =>
      rw [stored] at stored'
      cases stored'
      simp [kind',signed] at kind
    | native stored' kind' =>
      rw [stored] at stored'
      cases stored'
      simp [kind',signed] at kind
    | shape tar | chain tar =>
      obtain ⟨_,_,eq⟩ := no stored tar
      simp [eq,signed] at kind
  | family stored kind all =>
    cases two with
    | ordinary stored' kind' =>
      rw [stored] at stored'
      cases stored'
      simp [kind,signed] at kind'
    | family stored' _ all' =>
      rw [stored] at stored'
      cases stored'
      rw [reads_same all all']
    | native stored' kind' =>
      rw [stored] at stored'
      cases stored'
      rw [kind] at kind'
      cases kind'
    | shape tar | chain tar =>
      obtain ⟨_,_,eq⟩ := no stored tar
      rw [kind] at eq
      cases eq
  | native stored kind =>
    cases two with
    | ordinary stored' kind' =>
      rw [stored] at stored'
      cases stored'
      simp [kind,signed] at kind'
    | family stored' kind' =>
      rw [stored] at stored'
      cases stored'
      rw [kind] at kind'
      cases kind'
    | native => rfl
    | shape tar | chain tar =>
      obtain ⟨_,_,eq⟩ := no stored tar
      rw [kind] at eq
      cases eq
  | shape tar get plain =>
    cases two with
    | ordinary stored kind =>
      obtain ⟨_,_,eq⟩ := no stored tar
      simp [eq,signed] at kind
    | family stored kind | native stored kind =>
      obtain ⟨_,_,eq⟩ := no stored tar
      rw [kind] at eq
      cases eq
    | shape tar' get' _ =>
      rw [tar] at tar'
      cases tar'
      rw [get] at get'
      cases get'
      rfl
    | chain tar' get' path =>
      rw [tar] at tar'
      cases tar'
      rw [get] at get'
      cases get'
      rw [plain] at path
      cases path
  | chain tar get path walk =>
    cases two with
    | ordinary stored kind =>
      obtain ⟨_,_,eq⟩ := no stored tar
      simp [eq,signed] at kind
    | family stored kind | native stored kind =>
      obtain ⟨_,_,eq⟩ := no stored tar
      rw [kind] at eq
      cases eq
    | shape tar' get' plain =>
      rw [tar] at tar'
      cases tar'
      rw [get] at get'
      cases get'
      rw [plain] at path
      cases path
    | chain tar' get' _ walk' =>
      rw [tar] at tar'
      cases tar'
      rw [chain_same walk walk']

theorem fault_same {f : Frame} {a b : Option admission.Verdict} (one : Fault g keep f a)
    (two : Fault g keep f b) : a = b := by
  cases one with
  | body stored live breaks =>
    cases two with
    | body _ _ breaks' => exact breaks_same breaks breaks'
    | waiting stored' wait =>
      rw [stored] at stored'
      cases stored'
      rw [live] at wait
      cases wait
    | other no => exact (no _ rfl).elim
  | waiting stored wait =>
    cases two with
    | body stored' live =>
      rw [stored] at stored'
      cases stored'
      rw [live] at wait
      cases wait
    | waiting => rfl
    | other no => exact (no _ rfl).elim
  | other no =>
    cases two with
    | body => exact (no _ rfl).elim
    | waiting => exact (no _ rfl).elim
    | other => rfl

theorem below_same {f : Frame} {cs ds : List Frame} (one : Below g keep f cs)
    (two : Below g keep f ds) : cs = ds := by
  cases one with
  | body stored live kids named =>
    cases two with
    | body stored' _ kids' named' =>
      rw [stored] at stored'
      cases stored'
      rw [children_same kids kids',names_same named named']
    | waiting stored' wait =>
      rw [stored] at stored'
      cases stored'
      rw [live] at wait
      cases wait
  | waiting stored wait =>
    cases two with
    | body stored' live =>
      rw [stored] at stored'
      cases stored'
      rw [live] at wait
      cases wait
    | waiting stored' =>
      rw [stored] at stored'
      cases stored'
      rfl
  | level get view kids named up =>
    cases two with
    | level get' view' kids' named' up' =>
      rw [get] at get'
      cases get'
      rw [view] at view'
      cases view'
      rw [children_same kids kids',names_same named named',around_same up up']
  | expr kids => cases two with | expr kids' => rw [children_same kids kids']
  | rows kids => cases two with | rows kids' => rw [children_same kids kids']
  | head => cases two; rfl
  | patterns => cases two; rfl

theorem judges_same {fs : List Frame} {v w : admission.Verdict} (one : Judges g keep fs v)
    (two : Judges g keep fs w) : v = w := by
  induction one with
  | done => cases two; rfl
  | fault bad =>
    cases two with
    | fault bad' => exact Option.some.inj (fault_same bad bad')
    | pass quiet => exact nomatch fault_same bad quiet
  | pass quiet down _ ih =>
    cases two with
    | fault bad => exact nomatch fault_same quiet bad
    | pass _ down' rest =>
      cases below_same down down'
      exact ih rest

theorem validated_same {d : ParentGraph.Network} {e : host.Entry} {v w : admission.Verdict}
    (one : Validated g d e v) (two : Validated g d e w) : v = w := by
  obtain ⟨keep,list,judged⟩ := one
  obtain ⟨keep',list',judged'⟩ := two
  have eq : keep = keep' := by
    funext i
    rw [Bool.eq_iff_iff,list,list']
  subst eq
  exact judges_same judged judged'

end RustM4.HostRules
