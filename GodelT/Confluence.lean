import GodelT.Syntax

inductive Star : (Exp α) → (Exp α) → Type
  | step : (x →β y) → Star x y
  | refl : Star x x
  | trans: Star x y → Star y z → Star x z

def Star_appf (f_Star_f' : Star f f') : Star (f ⬝ x) (f' ⬝ x) :=
  match f_Star_f' with
  | Star.step f_R_f' => Star.step (f_R_f'.app_f)
  | Star.refl => Star.refl
  | Star.trans f_Star_g g_Star_f' => Star.trans (Star_appf f_Star_g) (Star_appf g_Star_f')

def Star_appx (x_Star_x' : Star x x') : Star (f ⬝ x) (f ⬝ x') :=
  match x_Star_x' with
  | Star.step x_R_x' => Star.step (x_R_x'.app_x)
  | Star.refl => Star.refl
  | Star.trans x_Star_g g_Star_x' => Star.trans (Star_appx x_Star_g) (Star_appx g_Star_x')

theorem confluence {e e₁ e₂ : Exp α} : (e →β e₁) → (e →β e₂) → ∃ e₃, Nonempty (Star e₁ e₃) ∧ Nonempty (Star e₂ e₃) :=
  by
  intro e_R_e₁
  induction e_R_e₁ ; all_goals clear e e₁ α
  case K α β x y =>
    intro Ke₁y_R_e₂
    cases Ke₁y_R_e₂
    · apply Exists.intro x
      apply And.intro
      constructor ; apply Star.refl
      constructor ; apply Star.refl
    · rename_i e Ke₁_R_e
      cases Ke₁_R_e
      · rename_i e absurd ; cases absurd
      · rename_i e₁' e₁_R_e₁'
        apply Exists.intro e₁'
        apply And.intro
        constructor ; apply Star.step ; assumption
        constructor ; apply Star.step ; apply R.K
    · rename_i y' y_R_y'
      apply Exists.intro x
      apply And.intro
      constructor ; apply Star.refl
      constructor ; apply Star.step ; apply R.K
  case S α β γ x y z =>
    intro Sxyz_R_e₂
    cases Sxyz_R_e₂
    · apply Exists.intro (x ⬝ z ⬝ (y ⬝ z))
      apply And.intro
      constructor ; apply Star.refl
      constructor ; apply Star.refl
    · rename_i e Sxy_R_e
      cases Sxy_R_e
      · rename_i e Sx_R_e
        cases Sx_R_e
        · rename_i e absurd ; cases absurd
        · rename_i x' x_R_x'
          apply Exists.intro (x' ⬝ z ⬝ (y ⬝ z))
          apply And.intro
          constructor ; apply Star.step ; exact x_R_x'.app_f.app_f
          constructor ; apply Star.step ; apply R.S
      · rename_i y' y_R_y'
        apply Exists.intro (x ⬝ z ⬝ (y' ⬝ z))
        apply And.intro
        constructor ; apply Star.step ; exact y_R_y'.app_f.app_x
        constructor ; apply Star.step ; apply R.S
    · rename_i z' z_R_z'
      apply Exists.intro (x ⬝ z' ⬝ (y ⬝ z'))
      apply And.intro
      constructor ; apply Star.trans ; apply Star.step ; exact z_R_z'.app_x.app_f ; apply Star.step ; exact z_R_z'.app_x.app_x
      constructor ; apply Star.step ; apply R.S
  case app_f α β f f' x f_R_f' f_IH =>
    intro fx_R_e₂
    cases fx_R_e₂
    · cases f_R_f'
      · rename_i e absurd ; cases absurd
      · rename_i e₂' e₂_R_e₂'
        apply Exists.intro e₂'
        apply And.intro
        constructor ; apply Star.step ; apply R.K
        constructor ; apply Star.step ; assumption
    · rename_i γ y' x'
      cases f_R_f'
      · rename_i e Sx_R_e
        cases Sx_R_e
        · rename_i e absurd ; cases absurd
        · rename_i x'' x'_R_x''
          apply Exists.intro (x'' ⬝ x ⬝ (y' ⬝ x))
          apply And.intro
          constructor ; apply Star.step ; apply R.S
          constructor ; apply Star.trans; apply Star.step; apply x'_R_x''.app_f.app_f; apply Star.refl
      · rename_i y'' y'_R_y''
        apply Exists.intro (x' ⬝ x ⬝ (y'' ⬝ x))
        apply And.intro
        constructor ; apply Star.step ; apply R.S
        constructor ; apply Star.trans; apply Star.step; apply y'_R_y''.app_f.app_x; apply Star.refl
    · rename_i g f_R_g
      specialize f_IH f_R_g ; rcases f_IH with ⟨e₃, f'_Star_e₃, g_Star_e₃⟩; rcases f'_Star_e₃ with ⟨f'_Star_e₃⟩ ; rcases g_Star_e₃ with ⟨g_Star_e₃⟩
      apply Exists.intro (e₃ ⬝ x)
      apply And.intro
      constructor ; apply Star_appf ; assumption
      constructor ; apply Star_appf ; assumption
    · rename_i x' x_R_x'
      apply Exists.intro (f' ⬝ x')
      apply And.intro
      constructor ; apply Star.step ; apply x_R_x'.app_x
      constructor ; apply Star.step ; apply f_R_f'.app_f
    · rename_i g
      rcases f_R_f'
      · rename_i β e recNe₂_R_e
        cases recNe₂_R_e
        · rename_i e absurd ; cases absurd
        · rename_i e₂' e₂_R_e₂'
          apply Exists.intro e₂'
          apply And.intro
          constructor ; apply Star.step ; apply R.recN_zero
          constructor ; apply Star.step ; assumption
      · rename_i β g' g_R_g'
        apply Exists.intro e₂
        apply And.intro
        constructor ; apply Star.step ; apply R.recN_zero
        constructor ; apply Star.refl
    · rename_i n z g
      cases f_R_f'
      · rename_i e recNz_R_e
        cases recNz_R_e
        · rename_i e absurd ; cases absurd
        · rename_i z' z_R_z'
          apply Exists.intro (g ⬝ n ⬝ (Exp.recN ⬝ z' ⬝ g ⬝ n))
          apply And.intro
          constructor ; apply Star.step ; apply R.recN_succ
          constructor ; apply Star.step ; apply z_R_z'.app_x.app_f.app_f.app_x
      · rename_i g' g_R_g'
        apply Exists.intro (g' ⬝ n ⬝ (Exp.recN ⬝ z ⬝ g' ⬝ n))
        apply And.intro
        constructor ; apply Star.step ; apply R.recN_succ
        constructor ; apply Star.trans; apply Star.step; apply g_R_g'.app_f.app_f ; apply Star.step ; apply g_R_g'.app_x.app_f.app_x
  case app_x α β f x x' x_R_x' x_IH =>
    intro fx_R_e₂ ; cases fx_R_e₂
    · apply Exists.intro e₂
      apply And.intro
      constructor ; apply Star.step ; apply R.K
      constructor ; apply Star.refl
    · rename_i γ y₁ x₁
      apply Exists.intro (x₁ ⬝ x' ⬝ (y₁ ⬝ x'))
      apply And.intro
      constructor ; apply Star.step ; apply R.S
      constructor ; apply Star.trans; apply Star.step ; apply x_R_x'.app_x.app_f ; apply Star.step ; apply x_R_x'.app_x.app_x
    · rename_i f' f_R_f'
      apply Exists.intro (f' ⬝ x')
      apply And.intro
      constructor ; apply Star.step ; apply R.app_f ; assumption
      constructor ; apply Star.step ; apply R.app_x ; assumption
    · rename_i y x_R_y
      specialize x_IH x_R_y ; rcases x_IH with ⟨e₃, x'_Star_e₃, y_Star_e₃⟩; rcases x'_Star_e₃ with ⟨x'_Star_e₃⟩ ; rcases y_Star_e₃ with ⟨y_Star_e₃⟩
      apply Exists.intro (f ⬝ e₃)
      apply And.intro
      constructor ; apply Star_appx ; assumption
      constructor ; apply Star_appx ; assumption
    · rename_i f
      rcases x_R_x'
    · rename_i n z f ; cases x_R_x'
      · rename_i e absurd ; cases absurd
      · rename_i n' n_R_n'
        apply Exists.intro (f ⬝ n' ⬝ (Exp.recN ⬝ z ⬝ f ⬝ n'))
        apply And.intro
        constructor ; apply Star.step ; apply R.recN_succ
        constructor ; apply Star.trans; apply Star.step ; apply n_R_n'.app_x.app_f ; apply Star.step; apply n_R_n'.app_x.app_x
  case recN_zero α z f =>
    intro recNzf0_R_e₂
    cases recNzf0_R_e₂
    · rename_i e recNzf_R_e ; cases recNzf_R_e
      · rename_i e recNz_R_e ; cases recNz_R_e
        · rename_i e absurd ; cases absurd
        · rename_i z' z_R_z'
          apply Exists.intro z'
          apply And.intro
          constructor ; apply Star.step ; assumption
          constructor ; apply Star.step ; apply R.recN_zero
      · rename_i f' f_R_f'
        apply Exists.intro z
        apply And.intro
        constructor ; apply Star.refl
        constructor ; apply Star.step; apply R.recN_zero
    · rename_i e absurd ; cases absurd
    · apply Exists.intro z
      apply And.intro
      constructor; apply Star.refl
      constructor; apply Star.refl
  case recN_succ α n z f =>
    intro recNzfsuccn_R_e₂
    cases recNzfsuccn_R_e₂
    · rename_i e recNzf_R_e ; cases recNzf_R_e
      · rename_i e recNz_R_e ; cases recNz_R_e
        · rename_i e absurd; cases absurd
        · rename_i z' z_R_z'
          apply Exists.intro (f ⬝ n ⬝ (Exp.recN ⬝ z' ⬝ f ⬝ n))
          apply And.intro
          constructor ; apply Star.step ; apply z_R_z'.app_x.app_f.app_f.app_x
          constructor ; apply Star.step ; apply R.recN_succ
      · rename_i f' f_R_f'
        apply Exists.intro (f' ⬝ n ⬝ (Exp.recN ⬝ z ⬝ f' ⬝ n))
        apply And.intro
        constructor ; apply Star.trans ; apply Star.step; apply f_R_f'.app_f.app_f; apply Star.step; apply f_R_f'.app_x.app_f.app_x
        constructor ; apply Star.step ; apply R.recN_succ
    · rename_i e succn_R_e ; cases succn_R_e
      · rename_i e absurd; cases absurd
      · rename_i n' n_R_n'
        apply Exists.intro (f ⬝ n' ⬝ (Exp.recN ⬝ z ⬝ f ⬝ n'))
        apply And.intro
        constructor; apply Star.trans; apply Star.step; apply n_R_n'.app_x.app_f ; apply Star.step ; apply n_R_n'.app_x.app_x
        constructor; apply Star.step; apply R.recN_succ
    · apply Exists.intro (f ⬝ n ⬝ (Exp.recN ⬝ z ⬝ f ⬝ n))
      apply And.intro
      constructor ; apply Star.refl
      constructor ; apply Star.refl
