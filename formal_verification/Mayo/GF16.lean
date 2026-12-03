/-
  Mayo.GF16 — GF(16) = F₂[x] / (x⁴ + x + 1), exactly as `src/gf16.rs::mul`.

  An element is a 4-bit vector `b₀ + b₁x + b₂x² + b₃x³` (bit `k` of `val`
  is `bₖ`). Addition is XOR. Multiplication is a *transcription* of the
  Rust `const fn mul(a: u8, b: u8) -> u8` on 8-bit words (`BitVec 8` has
  the same wrapping semantics as `u8`; no product here exceeds 7 bits):

      p   = (a & 1)·b ^ (a & 2)·b ^ (a & 4)·b ^ (a & 8)·b   -- carry-less
      top = p & 0xf0
      (p ^ (top >> 4) ^ (top >> 3)) & 0x0f                  -- x⁴ = x + 1

  The field axioms used downstream are all checked by `decide` over the
  16 (or 16², 16³) concrete cases, so this file also certifies that the
  Rust bit trick really is the field multiplication: commutative,
  associative, distributive, with unit 1 and `x · (x³ + 1) = 1`.

  `refMul` is the bit-serial ("Russian peasant") multiply of the
  spec-mirror `host-tests/src/reference.rs::gf_mul`; `mul_eq_refMul`
  shows the optimised and the reference multiply agree everywhere.
-/

namespace Mayo

/-- One GF(16) element as its 4-bit polynomial-basis representation. -/
structure GF16 where
  val : BitVec 4
deriving DecidableEq, Repr

/-- Literal syntax `(9 : GF16)` = the nibble `9` = `x³ + 1`. -/
instance (n : Nat) : OfNat GF16 n := ⟨⟨BitVec.ofNat 4 n⟩⟩

/-- `src/gf16.rs::mul`, verbatim on `u8` (= `BitVec 8`). -/
def rustMul (a b : BitVec 8) : BitVec 8 :=
  let p := ((a &&& 1) * b) ^^^ ((a &&& 2) * b) ^^^ ((a &&& 4) * b) ^^^ ((a &&& 8) * b)
  let top := p &&& 0xf0
  (p ^^^ (top >>> 4) ^^^ (top >>> 3)) &&& 0x0f

/-- `host-tests/src/reference.rs::gf_mul`: shift-and-add, reducing by
    `x⁴ + x + 1 = 0x13` whenever bit 4 appears. -/
def refMul (a b : BitVec 8) : BitVec 8 :=
  let step (st : BitVec 8 × BitVec 8 × BitVec 8) : BitVec 8 × BitVec 8 × BitVec 8 :=
    let (r, a, b) := st
    let r := if b &&& 1 == 1 then r ^^^ a else r
    let b := b >>> 1
    let a := a <<< 1
    let a := if a &&& 0x10 != 0 then a ^^^ 0x13 else a
    (r, a, b)
  (step (step (step (step (0, a, b))))).1

namespace GF16

/-- Field addition: XOR of the bit patterns. -/
instance : Add GF16 := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩

/-- Field multiplication: the Rust `mul` on the zero-extended bytes. -/
instance : Mul GF16 :=
  ⟨fun a b => ⟨(rustMul (a.val.zeroExtend 8) (b.val.zeroExtend 8)).truncate 4⟩⟩

/-- The element with bit pattern `v`. -/
def ofFin (v : Fin 16) : GF16 := ⟨BitVec.ofNat 4 v.val⟩

/-- Bit `k` of an element (the coefficient of `xᵏ`). -/
def bit (a : GF16) (k : Nat) : Bool := a.val.getLsbD k

/-- Build an element from its four bits `(b₀, b₁, b₂, b₃)`. -/
def ofBits (b0 b1 b2 b3 : Bool) : GF16 :=
  ⟨BitVec.ofNat 4 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat)⟩

/-- `∀ a : GF16` is decidable by enumerating the 16 bit patterns. -/
instance decForall (p : GF16 → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ i : Fin 16, p ⟨BitVec.ofFin i⟩)
    ⟨fun h a => h a.val.toFin, fun h _ => h _⟩

-- ============================================================================
-- Field laws (all by exhaustive evaluation)
-- ============================================================================

theorem add_comm : ∀ a b : GF16, a + b = b + a := by decide
theorem add_assoc : ∀ a b c : GF16, a + b + c = a + (b + c) := by decide +kernel
theorem add_zero : ∀ a : GF16, a + 0 = a := by decide
theorem zero_add : ∀ a : GF16, 0 + a = a := by decide
/-- Characteristic 2: every element is its own additive inverse. -/
theorem add_self : ∀ a : GF16, a + a = 0 := by decide

theorem mul_comm : ∀ a b : GF16, a * b = b * a := by decide
theorem mul_assoc : ∀ a b c : GF16, a * b * c = a * (b * c) := by decide +kernel
theorem mul_add : ∀ a b c : GF16, a * (b + c) = a * b + a * c := by decide +kernel
theorem add_mul : ∀ a b c : GF16, (a + b) * c = a * c + b * c := by decide +kernel
theorem one_mul : ∀ a : GF16, 1 * a = a := by decide
theorem mul_one : ∀ a : GF16, a * 1 = a := by decide
theorem zero_mul : ∀ a : GF16, 0 * a = 0 := by decide
theorem mul_zero : ∀ a : GF16, a * 0 = 0 := by decide

/-- `x⁻¹ = x³ + 1 = 9`: the constant `xor_mul_x_inv` multiplies by. -/
theorem mul_two_nine : (2 : GF16) * 9 = 1 := by decide

/-- `x · x³ = x⁴ = x + 1` (the defining relation; Rust spot check). -/
theorem mul_two_eight : (2 : GF16) * 8 = 3 := by decide

/-- `a⁻¹ = a¹⁴` (Fermat in the multiplicative group of order 15). -/
def inv (a : GF16) : GF16 :=
  let a2 := a * a
  let a4 := a2 * a2
  let a8 := a4 * a4
  a8 * a4 * a2

/-- GF(16) is a field: every non-zero element is invertible. -/
theorem mul_inv : ∀ a : GF16, a ≠ 0 → a * inv a = 1 := by decide

/-- The optimised Rust multiply agrees with the bit-serial reference on
    all nibble inputs. -/
theorem mul_eq_refMul :
    ∀ a b : GF16, a * b = ⟨(refMul (a.val.zeroExtend 8) (b.val.zeroExtend 8)).truncate 4⟩ := by
  decide +kernel

/-- `rustMul` never leaves the low nibble (so `truncate 4` loses nothing). -/
theorem rustMul_lt_16 :
    ∀ a b : GF16, rustMul (a.val.zeroExtend 8) (b.val.zeroExtend 8) < 16 := by
  decide +kernel

/-- `ofBits` is the inverse of `bit`. -/
theorem ofBits_bit : ∀ a : GF16, ofBits (a.bit 0) (a.bit 1) (a.bit 2) (a.bit 3) = a := by
  decide

-- `ac_rfl` support for sums.
instance : Std.Associative (α := GF16) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := GF16) (· + ·) := ⟨add_comm⟩

end GF16

-- ============================================================================
-- Σ_{v=0..15} v · bins[v]
-- ============================================================================

/-- `Σ_{v=0..15} f v`. -/
def sum16 (f : Fin 16 → GF16) : GF16 :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

/-- `Σ_{v=0..15} v · bins[v]`, the value `multiply_bins` must produce. -/
def dot16 (bins : Fin 16 → GF16) : GF16 := sum16 (fun v => GF16.ofFin v * bins v)

/-- Pointwise sum of two bin sets (Rust: per-limb XOR). -/
def addBins (b c : Fin 16 → GF16) : Fin 16 → GF16 := fun v => b v + c v

/-- The bin set with `x` in bin `v` and zero elsewhere. -/
def single (v : Fin 16) (x : GF16) : Fin 16 → GF16 := fun w => if w = v then x else 0

/-- The all-zero bin set. -/
def zeroBins : Fin 16 → GF16 := fun _ => 0

theorem dot16_add (b c : Fin 16 → GF16) : dot16 (addBins b c) = dot16 b + dot16 c := by
  simp only [dot16, sum16, addBins, GF16.mul_add]
  ac_rfl

theorem dot16_single : ∀ (v : Fin 16) (x : GF16), dot16 (single v x) = GF16.ofFin v * x := by
  decide +kernel

theorem dot16_zero : dot16 zeroBins = 0 := by decide

end Mayo
