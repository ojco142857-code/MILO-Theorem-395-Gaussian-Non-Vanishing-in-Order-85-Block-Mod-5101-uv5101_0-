import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

/-!
# Teorema #395 de MILO (`uv5101_0`) — Verificación Estructural Completa

Este módulo certifica el Teorema #395 (`uv5101_0`) junto con cinco motores estructurales:
1. Primalidad de `5101`, norma unitaria y orden exacto `425 = 5 * 85` de `h17_5101 = (3160, 2735)`
   en `GZ 5101`, más la multiplicatividad de la norma cuadrática en `GZ s`.
2. Equivalencia exacta entre la exponenciación binaria `gp` y la potencia iterada lineal `gpLin`
   sobre todo el bloque `r : Fin 85`.
3. Puente algebraico `red_alg` sobre el cuerpo `ZMod 5101`: para `U, V ≠ 0`,
   `(v U + u V = v U - u V ∨ (v U + u V) + (v U - u V) = 0) ↔ (u = 0 ∨ v = 0)`.
4. Cierre completo de las `425 = 5 * 85` parejas `(k : Fin 5, r : Fin 85)` combinando
   las `5` clases alcanzables de `h661_5101^(255 k + 2)` con `uv5101_0`.
5. Testigos aritméticos exactos (incluida la necesidad de `r = 0`) y Teorema Maestro unificado.
-/

namespace MILO.Teorema395Verificado

abbrev GZ (s : ℕ) := ZMod s × ZMod s

def gm {s : ℕ} (z w : GZ s) : GZ s :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gnorm {s : ℕ} (z : GZ s) : ZMod s :=
  z.1 ^ 2 + z.2 ^ 2

def gpBinAux {s : ℕ} : ℕ → GZ s → ℕ → GZ s → GZ s
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gpBinAux fuel (gm b b) (e / 2) (if e % 2 = 1 then gm acc b else acc)

def gp {s : ℕ} (z : GZ s) (e : ℕ) : GZ s :=
  gpBinAux 16 z e (1, 0)

def gpLin {s : ℕ} (z : GZ s) : ℕ → GZ s
  | 0 => (1, 0)
  | n + 1 => gm (gpLin z n) z

def h17_5101 : GZ 5101 := (3160, 2735)
def h661_5101 : GZ 5101 := (681, 995)

abbrev checkUV5101 (m : ℕ) : Prop :=
  let Z := gp h17_5101 m
  (Z.1 = 0 ∨ Z.2 = 0) → m = 0

/-- **Teorema #395 de MILO (`uv5101_0`).** -/
theorem uv5101_0 : ∀ r : Fin 85, checkUV5101 r.val := by decide

/-! ### Motor 1 — Primalidad de `5101`, norma unitaria y orden `425 = 5 * 85` de `h17_5101` -/

theorem prime_5101 : Nat.Prime 5101 := by norm_num

theorem norma_multiplicativa_gz {s : ℕ} (z w : GZ s) :
    gnorm (gm z w) = gnorm z * gnorm w := by
  simp [gnorm, gm]
  ring

theorem norma_unitaria_y_orden_h17_5101 :
    gnorm h17_5101 = 1 ∧
    gnorm h661_5101 = 1 ∧
    gp h17_5101 425 = (1, 0) ∧
    gp h17_5101 85 ≠ (1, 0) ∧
    gp h17_5101 25 ≠ (1, 0) ∧
    5 * 85 = 425 := by
  decide

/-! ### Motor 2 — Equivalencia exacta `gp = gpLin` sobre todo `r : Fin 85` -/

theorem equivalencia_gp_gpLin_bloque0 :
    ∀ r : Fin 85, gp h17_5101 r.val = gpLin h17_5101 r.val := by
  decide

/-! ### Motor 3 — Puente algebraico `red_alg` en `ZMod 5101` -/

theorem red_alg_5101 (u v U V : ZMod 5101) (hU : U ≠ 0) (hV : V ≠ 0) :
    let D := v * U + u * V
    let Dp := v * U - u * V
    (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0) := by
  have h2ne : (2 : ZMod 5101) ≠ 0 := by decide
  have : Fact (Nat.Prime 5101) := ⟨prime_5101⟩
  intro D Dp
  constructor
  · rintro (heq | hsum)
    · left
      have h1 : (2 : ZMod 5101) * (u * V) = 0 := by
        have : D - Dp = 0 := sub_eq_zero.mpr heq
        linear_combination this
      have h2 : u * V = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
      exact (mul_eq_zero.mp h2).resolve_right hV
    · right
      have h1 : (2 : ZMod 5101) * (v * U) = 0 := by linear_combination hsum
      have h2 : v * U = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
      exact (mul_eq_zero.mp h2).resolve_right hU
  · rintro (hu | hv)
    · left; simp [D, Dp, hu]
    · right; simp [D, Dp, hv]

/-! ### Motor 4 — Cierre completo de las `425 = 5 * 85` parejas `(k : Fin 5, r : Fin 85)` -/

theorem no_anulacion_5_clases_h661_5101 :
    Nat.gcd 4080 1275 = 255 ∧ 1275 / 255 = 5 ∧
    ∀ k : Fin 5,
      let z := gp h661_5101 (255 * k.val + 2)
      z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  refine ⟨by decide, by decide, ?_⟩
  decide

theorem cierre_subbloque_425_parejas_5101 (k : Fin 5) (r : Fin 85) :
    let Z := gp h17_5101 r.val
    let H := gp h661_5101 (255 * k.val + 2)
    let D := Z.2 * H.1 + Z.1 * H.2
    let Dp := Z.2 * H.1 - Z.1 * H.2
    (D = Dp ∨ D + Dp = 0) → r.val = 0 := by
  intro Z H D Dp h
  have hH := no_anulacion_5_clases_h661_5101.2.2 k
  have huv : Z.1 = 0 ∨ Z.2 = 0 := (red_alg_5101 Z.1 Z.2 H.1 H.2 hH.1 hH.2).mp h
  exact uv5101_0 r huv

/-! ### Motor 5 — Testigos exactos (necesidad de `r = 0`) y Teorema Maestro -/

theorem testigos_aritmeticos_uv5101_0 :
    gp h17_5101 0 = (1, 0) ∧
    gp h17_5101 1 = (3160, 2735) ∧
    gp h17_5101 2 = (784, 3012) ∧
    gp h17_5101 42 = (4636, 1004) ∧
    gp h17_5101 84 = (3965, 4864) := by
  decide

theorem teorema_395_maestro :
    (∀ r : Fin 85, checkUV5101 r.val) ∧
    (gnorm h17_5101 = 1 ∧ gp h17_5101 425 = (1, 0)) ∧
    (∀ r : Fin 85, gp h17_5101 r.val = gpLin h17_5101 r.val) ∧
    (∀ (k : Fin 5) (r : Fin 85),
      let Z := gp h17_5101 r.val
      let H := gp h661_5101 (255 * k.val + 2)
      (Z.2 * H.1 + Z.1 * H.2 = Z.2 * H.1 - Z.1 * H.2 ∨
       (Z.2 * H.1 + Z.1 * H.2) + (Z.2 * H.1 - Z.1 * H.2) = 0) → r.val = 0) := by
  refine ⟨uv5101_0,
          ⟨norma_unitaria_y_orden_h17_5101.1, norma_unitaria_y_orden_h17_5101.2.2.1⟩,
          equivalencia_gp_gpLin_bloque0,
          cierre_subbloque_425_parejas_5101⟩

#print axioms uv5101_0
#print axioms prime_5101
#print axioms norma_multiplicativa_gz
#print axioms norma_unitaria_y_orden_h17_5101
#print axioms equivalencia_gp_gpLin_bloque0
#print axioms red_alg_5101
#print axioms no_anulacion_5_clases_h661_5101
#print axioms cierre_subbloque_425_parejas_5101
#print axioms testigos_aritmeticos_uv5101_0
#print axioms teorema_395_maestro

end MILO.Teorema395Verificado
