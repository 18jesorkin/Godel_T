import GodelT.Syntax

def redAux (M : Exp α) : List ((N : Exp α) × M →β N) :=
  /-
  match M with
  | .app (.app .K x) y                          => [⟨x, R.K⟩]
  | .app (.app (.app .S x) y) z                 => [⟨x ⬝ z ⬝ (y ⬝ z), R.S⟩]
  | .app (.app (.app .recN z) f) .zero          => [⟨z, R.recN_zero⟩]
  | .app (.app (.app .recN z) f) (.app .succ n) => [⟨f ⬝ n ⬝ (.recN ⬝ z ⬝ f ⬝ n), R.recN_succ⟩]
  | _                                           => []
  -/
  match M with
  | @Exp.app α₁ β f x₁ =>
    match f with
    | @Exp.app α₂ _ f x₂ =>
      match f with
      | .K => [⟨x₂, R.K⟩]
      | @Exp.app α₃ _ f x₃ =>
        match α₃, α₂, α₁, f with
        |_,_,_, .S => [⟨x₃ ⬝ x₁ ⬝ (x₂ ⬝ x₁), R.S⟩]
        |_,_,_, .recN =>
          match x₁ with
          | .zero        => [⟨x₃, R.recN_zero⟩]
          | .app .succ n => [⟨x₂ ⬝ n ⬝ (.recN ⬝ x₃ ⬝ x₂ ⬝ n), R.recN_succ⟩]
          | _ => []
        | _,_,_,_ => []
      | _ => []
    | _ => []
  | _ => []

def redex (M : Exp α) : List ((N : Exp α) × M →β N) :=
  match M with
  | .app M N => (redAux (M ⬝ N))
            ++ ((redex M).map (fun M' => ⟨M'.fst ⬝ N, (M'.snd).app_f⟩))
            ++ ((redex N).map (fun N' => ⟨M ⬝ N'.fst, (N'.snd).app_x⟩))
  | _ => []

theorem redex_succ : redex (.succ ⬝ n) = (redex n).map (fun ⟨n', n_R_n'⟩ => ⟨.succ ⬝ n', .app_x n_R_n'⟩) :=
  by
  exact List.toList_toArray


theorem redex_complete {M M' : Exp α} : (M_R_M' : M →β M') → ⟨M', M_R_M'⟩ ∈ redex M :=
  by
  intro M_R_M'
  induction M_R_M'
  all_goals clear M M' α ; simp [redex, redAux]
  · rename_i α β f f' x f_R_f' f_IH
    apply Or.inr ; apply Or.inl
    apply Exists.intro ⟨f', f_R_f'⟩ ?_ ; simp
    assumption
  · rename_i α β f x x' x_R_x' x_IH
    apply Or.inr ; apply Or.inr
    apply Exists.intro ⟨x', x_R_x'⟩ ?_ ; simp
    assumption

inductive SN : Exp α → Type
| mk : (∀y : Exp α, R x y → SN y) → SN x


def num_succ : Exp α → Nat
  | .succ => 1
  | .app f x => num_succ f + num_succ x
  | _ => 0

def v (SN_M : @SN α M) : List (Exp α)  :=
  match SN_M with
  | SN.mk SN_M => (redex M).map (Sigma.fst) ++ (((redex M).map (fun ⟨M', M_R_M'⟩ => v (SN_M M' M_R_M'))).flatten)

theorem succ_v : (SN_M : SN M) → (SN_succM : SN (.succ ⬝ M)) → (.map (.succ ⬝ ·) (v SN_M)) = v SN_succM :=
  by
  intro SN_M
  induction SN_M ; clear M ; rename_i M SN_M M_IH
  intro SN_succM ; rcases SN_succM with ⟨SN_succM⟩
  calc
    List.map (.succ ⬝ ·) (v (SN.mk SN_M))
    = List.map (.succ ⬝ ·) (List.map (Sigma.fst) (redex M))
    ++List.map (.succ ⬝ ·) (.flatten $ List.map (fun ⟨M', M_R_M'⟩ => v (SN_M M' M_R_M')) (redex M))
      := by simp only [v] ; apply List.map_append
    _
    = List.map (.succ ⬝ ·) (List.map (Sigma.fst) (redex M))
    ++ List.flatten (List.map (List.map (.succ ⬝ ·)) $ List.map (fun ⟨M', M_R_M'⟩ => v (SN_M M' M_R_M')) (redex M))
      := by simp only [List.map_flatten]
    _
    = List.map (.succ ⬝ ·) (List.map (Sigma.fst) (redex M))
    ++ List.flatten (List.map (fun ⟨M', M_R_M'⟩ => List.map (.succ ⬝ ·) $ v (SN_M M' M_R_M')) (redex M))
      := by simp only [List.map_map] ; rfl
    _
    = List.map (.succ ⬝ ·) (List.map (Sigma.fst) (redex M))
    ++ List.flatten (List.map (fun ⟨M', M_R_M'⟩ => v (SN_succM (.succ ⬝ M') (.app_x M_R_M')) ) (redex M))
      := by
        refine (List.append_right_inj (List.map (fun x => Exp.succ ⬝ x) (List.map Sigma.fst (redex M)))).mpr ?_
        apply congr rfl
        apply List.map_congr_left
        intro M' M'_in_redex; rcases M' with ⟨M', M_R_M'⟩ ; simp
        specialize M_IH M' M_R_M' (SN_succM (Exp.succ ⬝ M') M_R_M'.app_x)
        assumption
    _
    = List.map (.succ ⬝ ·) (List.map (Sigma.fst) (redex M))
    ++ List.flatten (List.map (fun succM' => v (SN_succM succM'.fst succM'.snd))
                  $ List.map (fun M' => (⟨.succ ⬝ (M'.fst), .app_x (M'.snd)⟩ : ( (e : Exp .nat) × ((.succ ⬝ M) →β e) ))) (redex M))
    := by
      refine (List.append_right_inj (List.map (fun x => Exp.succ ⬝ x) (List.map Sigma.fst (redex M)))).mpr ?_
      apply congr rfl
      simp [List.map_map]
    _
    = List.map (Sigma.fst) (List.map (fun M' => (⟨.succ ⬝ (M'.fst), R.app_x (M'.snd)⟩)) (redex M))
    ++ List.flatten (List.map (fun succM' => v (SN_succM succM'.fst succM'.snd))
                  $ List.map (fun M' => (⟨.succ ⬝ (M'.fst), .app_x (M'.snd)⟩ : (e : Exp .nat) × ((.succ ⬝ M) →β e) )) (redex M))
    := by
      refine (List.append_left_inj (List.map (fun succM' => v (SN_succM succM'.fst succM'.snd)) (List.map (fun M' => (⟨.succ ⬝ (M'.fst), .app_x (M'.snd)⟩ : (e : Exp .nat) × ((.succ ⬝ M) →β e) )) (redex M))).flatten).mpr ?_
      simp only [List.map_map] ; apply List.map_congr_left
      exact fun a a_1 => Function.comp_apply

theorem succ_len_v : (SN_M : SN M) → (SN_succM : SN (.succ ⬝ M)) → (v SN_M).length = (v SN_succM).length :=
  by
  intro SN_M SN_succM
  rewrite [← succ_v SN_M SN_succM]
  apply Eq.symm
  exact List.length_map fun x => Exp.succ ⬝ x

theorem step_redex {M M' : Exp α} : (M_R_M' : M →β M') → ∃ l₁ l₂, redex M = l₁ ++ [⟨M',M_R_M'⟩] ++ l₂ :=
  by
  intro M_R_M'
  have in_redex := redex_complete M_R_M'
  revert in_redex
  induction redex M
  case nil => intro absurd ; cases absurd
  case cons N redex' IH =>
    intro in_redex
    cases in_redex
    case head =>
      apply Exists.intro []
      apply Exists.intro redex'
      simp
    case tail in_redex' =>
      specialize IH in_redex'
      rcases IH with ⟨l₁, l₂, eq⟩
      apply Exists.intro (N :: l₁)
      apply Exists.intro l₂
      subst eq
      simp

theorem step_v {M M' : Exp α} (SN_M : ∀ M', M →β M' → SN M') : (M_R_M' : M →β M') → ∃ l₁ l₂ l₃ l₄ : List (Exp α), (v $ SN.mk SN_M) = (l₁ ++ [M'] ++ l₂) ++ l₃ ++ (v (SN_M M' M_R_M')) ++ l₄ :=
  by
  intro M_R_M'
  simp only [v]
  have eq := step_redex M_R_M' ; rcases eq with ⟨l₁, l₂, eq⟩
  rewrite [eq] ; clear eq
  have eq : List.map Sigma.fst (l₁ ++ [⟨M', M_R_M'⟩] ++ l₂) = (List.map Sigma.fst l₁) ++ [M'] ++ (List.map Sigma.fst l₂) :=
    by
    rewrite [List.map_append, List.map_append] ; rfl
  rewrite [eq] ; clear eq
  rewrite [List.map_append, List.map_append,
          List.flatten_append, List.flatten_append]
  simp only [List.map, List.flatten]
  have eq : (v (SN_M M' M_R_M')).append [] = v (SN_M M' M_R_M') :=
    by
    apply List.append_nil
  rewrite [eq] ; clear eq
  apply Exists.intro (List.map Sigma.fst l₁)
  apply Exists.intro (List.map Sigma.fst l₂)
  apply Exists.intro ((List.map (fun x => v (SN_M x.fst x.snd)) l₁).flatten)
  apply Exists.intro (List.map (fun x => v (SN_M x.fst x.snd)) l₂).flatten
  simp only [List.append_assoc]

theorem step_len_v {M M' : Exp α} (SN_M : ∀ M', M →β M' → SN M') : (M_R_M' : M →β M') → (v $ SN_M M' M_R_M').length < (v $ SN.mk SN_M).length :=
  by
  intro M_R_M'
  have eq := step_v SN_M M_R_M' ; rcases eq with ⟨l₁,l₂,l₃,l₄,eq⟩
  rewrite [eq] ; clear eq
  simp [List.length_append]
  refine Nat.lt_add_left l₁.length ?_ ; rewrite [Nat.add_assoc]
  refine Nat.lt_add_left l₂.length ?_ ; rewrite [Nat.add_assoc]
  refine Nat.lt_add_left l₃.length ?_
  rewrite [Nat.add_comm, ← Nat.add_assoc]
  refine Nat.lt_add_right l₄.length ?_
  refine Nat.lt_add_of_pos_left ?_
  exact Nat.one_pos

/-
"Nat_lex (x₁,x₂) (y₁,y₂)" means "(x₁, x₂) <_lex (y₁, y₂)"
-/
def Nat_lex (p1 p2 : Nat × Nat) : Prop :=
  Prod.Lex (· < ·) (· < ·) p1 p2

theorem WellFounded.prod_lex {ra : α → α → Prop} {rb : β → β → Prop} (ha : WellFounded ra)
    (hb : WellFounded rb) : WellFounded (Prod.Lex ra rb) :=
  (Prod.lex ⟨_, ha⟩ ⟨_, hb⟩).wf


theorem lt_wellfounded : WellFounded fun x1 x2 : Nat => x1 < x2 :=
  by
  refine WellFounded.intro ?_
  intro x
  induction x
  · constructor
    intro y absurd
    cases absurd
  · rename_i n n_IH
    constructor
    intro y lt
    cases lt
    · assumption
    · rename_i le
      cases le
      · rcases n_IH with ⟨left, n_IH⟩
        constructor
        intro y' lt
        apply n_IH
        exact Nat.lt_succ_of_lt lt
      · rename_i m le
        rcases n_IH with ⟨left, n_IH⟩
        constructor
        intro y' lt
        apply n_IH
        have h₁ : y' < y'+1 := Nat.lt_add_one y'
        have h₂ : y' < m := by exact Nat.lt_trans lt le
        exact Nat.lt_succ_of_lt h₂


theorem lex_wellfounded : Acc Nat_lex (x,y) :=
  by
  refine WellFounded.apply ?_ (x, y)
  apply WellFounded.prod_lex
  · exact lt_wellfounded
  · exact lt_wellfounded
