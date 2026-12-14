import HECFacets.ContractionWeighted

namespace HECFacets

private theorem _nat_lt4_cases {n : Nat} (h : n < 4) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr rfl))
  | m + 4 => exact absurd (Nat.le_add_left 4 m) (Nat.not_le_of_gt h)

private theorem _nat_lt5_cases {n : Nat} (h : n < 5) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr (.inl rfl)))
  | 4 => exact .inr (.inr (.inr (.inr rfl)))
  | m + 5 => exact absurd (Nat.le_add_left 5 m) (Nat.not_le_of_gt h)

private theorem _nat_lt6_cases {n : Nat} (h : n < 6) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr (.inl rfl)))
  | 4 => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | 5 => exact .inr (.inr (.inr (.inr (.inr rfl))))
  | m + 6 => exact absurd (Nat.le_add_left 6 m) (Nat.not_le_of_gt h)

private theorem _nat_ge6_props {v : Nat} (h : 6 ≤ v) :
    ¬ (v < 6) ∧ v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 ∧ v ≠ 5 :=
  ⟨Nat.not_lt_of_ge h,
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide)⟩


/-!
Defines the five-state `K_{2,3}` transducer (`initK23`, `stepK23`, `capF6`) and the
party schedules for `F_{6+k}`. Proves contraction, boundary homology, graph cut validity,
party distinctness, and superbalance for every `k : Nat`.
-/

/-! ## 1. The `K_{2,3}` graph metric -/

/-- Graph distance metric on the complete bipartite graph `K_{2,3}` with bipartition
    `{0, 4} ⊔ {1, 2, 3}`: distance `0` on diagonal, `1` across parts, `2` within parts. -/
def phiK23 (s1 s2 : Fin 5) : Nat :=
  if s1 = s2 then 0
  else
    let side1 := (s1.val == 0) || (s1.val == 4)
    let side2 := (s2.val == 0) || (s2.val == 4)
    if side1 == side2 then 2 else 1

def boolDist (a b : Bool) : Nat := if a != b then 1 else 0

theorem boolDist_self (a : Bool) : boolDist a a = 0 := by cases a <;> rfl
theorem boolDist_symm (a b : Bool) : boolDist a b = boolDist b a := by cases a <;> cases b <;> rfl

/-! ## 2. Initializer `initK23` and step cell `stepK23` -/

/-- Eight-entry initializer mapping three input bits to a `K_{2,3}` state and one output bit. -/
def initK23 (x : Fin 8) : Fin 5 × Bool :=
  match x.val with
  | 0 => (⟨4, by decide⟩, false) -- 000: O
  | 1 => (⟨3, by decide⟩, false) -- 001: C
  | 2 => (⟨2, by decide⟩, false) -- 010: B
  | 3 => (⟨0, by decide⟩, false) -- 011
  | 4 => (⟨1, by decide⟩, false) -- 100: A
  | 5 => (⟨0, by decide⟩, false) -- 101
  | 6 => (⟨0, by decide⟩, false) -- 110
  | _ => (⟨0, by decide⟩, true)  -- 111: Z

/-- `initK23` satisfies the `K_{2,3}` state contraction condition on all input pairs. -/
theorem initK23_contraction :
    ∀ x1 x2 : Fin 8,
      phiK23 (initK23 x1).1 (initK23 x2).1 + boolDist (initK23 x1).2 (initK23 x2).2 ≤
        hammingDistNat 3 x1.val x2.val := by
  decide

/-- Step cell taking a `K_{2,3}` state and two input bits to a next state and two output bits. -/
def stepK23 (s : Fin 5) (u : Fin 4) : Fin 5 × Fin 4 :=
  match s.val, u.val with
  | 0, 0 => (⟨1, by decide⟩, ⟨1, by decide⟩) -- (0, 00) -> (1, 01): a_t moves 0 -> 1
  | 0, 1 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 0, 2 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 0, 3 => (⟨0, by decide⟩, ⟨3, by decide⟩) -- (0, 11) -> (0, 11): Z_rem stays 0
  | 1, 0 => (⟨1, by decide⟩, ⟨0, by decide⟩) -- (1, 00) -> (1, 00): A_cur stays 1
  | 1, 1 => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | 1, 2 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 3 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2, 0 => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | 2, 1 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 2, 2 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 2, 3 => (⟨2, by decide⟩, ⟨3, by decide⟩) -- (2, 11) -> (2, 11): B_pre stays 2
  | 3, 0 => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | 3, 1 => (⟨3, by decide⟩, ⟨1, by decide⟩) -- (3, 01) -> (3, 01): C stays 3
  | 3, 2 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 3, 3 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 4, 0 => (⟨4, by decide⟩, ⟨0, by decide⟩) -- (4, 00) -> (4, 00): O_rem stays 4
  | 4, 1 => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | 4, 2 => (⟨2, by decide⟩, ⟨0, by decide⟩) -- (4, 10) -> (2, 00): b_t moves 4 -> 2
  | _, _ => (⟨2, by decide⟩, ⟨1, by decide⟩)

/-- `stepK23` satisfies the `K_{2,3}` state contraction condition on all pairs. -/
theorem stepK23_contraction :
    ∀ (s1 s2 : Fin 5) (u1 u2 : Fin 4),
      phiK23 (stepK23 s1 u1).1 (stepK23 s2 u2).1 +
        hammingDistNat 2 (stepK23 s1 u1).2.val (stepK23 s2 u2).2.val ≤
      phiK23 s1 s2 + hammingDistNat 2 u1.val u2.val := by
  decide

/-! ## 3. Terminal cap `capF6` -/

/-- Input weights `alpha : Fin 9 → Nat` for the `F6` cap. -/
def capAlpha (i : Fin 9) : Nat :=
  match i.val with
  | 0 => 2
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 1
  | _ => 2

def capValS0 (x : Nat) : Nat :=
  if x < 256 then
    if x < 128 then
      if x < 64 then
        if x < 32 then
          if x < 16 then
            if x < 8 then
              if x < 4 then
                (if x < 2 then (if x < 1 then 6 else 71) else (if x < 3 then 38 else 103))
              else
                (if x < 6 then (if x < 5 then 14 else 79) else (if x < 7 then 46 else 111))
            else
              if x < 12 then
                (if x < 10 then (if x < 9 then 54 else 119) else (if x < 11 then 2102 else 2167))
              else
                (if x < 14 then (if x < 13 then 62 else 127) else (if x < 15 then 2110 else 2175))
          else
            if x < 24 then
              if x < 20 then
                (if x < 18 then (if x < 17 then 7 else 67) else (if x < 19 then 39 else 71))
              else
                (if x < 22 then (if x < 21 then 15 else 71) else (if x < 23 then 47 else 79))
            else
              if x < 28 then
                (if x < 26 then (if x < 25 then 55 else 103) else (if x < 27 then 2103 else 119))
              else
                (if x < 30 then (if x < 29 then 63 else 111) else (if x < 31 then 2111 else 127))
        else
          if x < 48 then
            if x < 40 then
              if x < 36 then
                (if x < 34 then (if x < 33 then 39 else 15) else (if x < 35 then 47 else 79))
              else
                (if x < 38 then (if x < 37 then 47 else 79) else (if x < 39 then 111 else 32847))
            else
              if x < 44 then
                (if x < 42 then (if x < 41 then 63 else 63) else (if x < 43 then 2111 else 127))
              else
                (if x < 46 then (if x < 45 then 262207 else 127) else (if x < 47 then 63 else 32895))
          else
            if x < 56 then
              if x < 52 then
                (if x < 50 then (if x < 49 then 47 else 79) else (if x < 51 then 111 else 32847))
              else
                (if x < 54 then (if x < 53 then 175 else 207) else (if x < 55 then 239 else 32975))
            else
              if x < 60 then
                (if x < 58 then (if x < 57 then 262207 else 127) else (if x < 59 then 63 else 32895))
              else
                (if x < 62 then (if x < 61 then 262335 else 255) else (if x < 63 then 191 else 33023))
      else
        if x < 96 then
          if x < 80 then
            if x < 72 then
              if x < 68 then
                (if x < 66 then (if x < 65 then 55 else 65655) else (if x < 67 then 2103 else 67703))
              else
                (if x < 70 then (if x < 69 then 63 else 119) else (if x < 71 then 2111 else 2167))
            else
              if x < 76 then
                (if x < 74 then (if x < 73 then 823 else 66423) else (if x < 75 then 2871 else 68471))
              else
                (if x < 78 then (if x < 77 then 831 else 887) else (if x < 79 then 2879 else 2935))
          else
            if x < 88 then
              if x < 84 then
                (if x < 82 then (if x < 81 then 63 else 119) else (if x < 83 then 2111 else 2167))
              else
                (if x < 86 then (if x < 85 then 262207 else 127) else (if x < 87 then 63 else 119))
            else
              if x < 92 then
                (if x < 90 then (if x < 89 then 831 else 887) else (if x < 91 then 2879 else 2935))
              else
                (if x < 94 then (if x < 93 then 262975 else 895) else (if x < 95 then 831 else 887))
        else
          if x < 112 then
            if x < 104 then
              if x < 100 then
                (if x < 98 then (if x < 97 then 262207 else 65599) else (if x < 99 then 63 else 65663))
              else
                (if x < 102 then (if x < 101 then 393279 else 63) else (if x < 103 then 262207 else 127))
            else
              if x < 108 then
                (if x < 106 then (if x < 105 then 262975 else 66367) else (if x < 107 then 831 else 66431))
              else
                (if x < 110 then (if x < 109 then 394047 else 831) else (if x < 111 then 262975 else 895))
          else
            if x < 120 then
              if x < 116 then
                (if x < 114 then (if x < 113 then 393279 else 63) else (if x < 115 then 262207 else 127))
              else
                (if x < 118 then (if x < 117 then 393407 else 191) else (if x < 119 then 262335 else 255))
            else
              if x < 124 then
                (if x < 122 then (if x < 121 then 394047 else 831) else (if x < 123 then 262975 else 895))
              else
                (if x < 126 then (if x < 125 then 394175 else 959) else (if x < 127 then 263103 else 1023))
    else
      if x < 192 then
        if x < 160 then
          if x < 144 then
            if x < 136 then
              if x < 132 then
                (if x < 130 then (if x < 129 then 14 else 79) else (if x < 131 then 46 else 111))
              else
                (if x < 134 then (if x < 133 then 46 else 111) else (if x < 135 then 1070 else 1135))
            else
              if x < 140 then
                (if x < 138 then (if x < 137 then 62 else 127) else (if x < 139 then 2110 else 2175))
              else
                (if x < 142 then (if x < 141 then 1086 else 1151) else (if x < 143 then 3134 else 3199))
          else
            if x < 152 then
              if x < 148 then
                (if x < 146 then (if x < 145 then 15 else 71) else (if x < 147 then 47 else 79))
              else
                (if x < 150 then (if x < 149 then 47 else 79) else (if x < 151 then 1071 else 1103))
            else
              if x < 156 then
                (if x < 154 then (if x < 153 then 63 else 111) else (if x < 155 then 2111 else 127))
              else
                (if x < 158 then (if x < 157 then 1087 else 127) else (if x < 159 then 3135 else 1151))
        else
          if x < 176 then
            if x < 168 then
              if x < 164 then
                (if x < 162 then (if x < 161 then 47 else 32783) else (if x < 163 then 111 else 32847))
              else
                (if x < 166 then (if x < 165 then 111 else 32847) else (if x < 167 then 1135 else 33871))
            else
              if x < 172 then
                (if x < 170 then (if x < 169 then 59 else 32831) else (if x < 171 then 63 else 32895))
              else
                (if x < 174 then (if x < 173 then 63 else 32895) else (if x < 175 then 1087 else 33919))
          else
            if x < 184 then
              if x < 180 then
                (if x < 178 then (if x < 177 then 111 else 32847) else (if x < 179 then 1135 else 33871))
              else
                (if x < 182 then (if x < 181 then 239 else 32975) else (if x < 183 then 1263 else 33999))
            else
              if x < 188 then
                (if x < 186 then (if x < 185 then 63 else 32895) else (if x < 187 then 1087 else 33919))
              else
                (if x < 190 then (if x < 189 then 191 else 33023) else (if x < 191 then 1215 else 34047))
      else
        if x < 224 then
          if x < 208 then
            if x < 200 then
              if x < 196 then
                (if x < 194 then (if x < 193 then 63 else 65663) else (if x < 195 then 2111 else 67711))
              else
                (if x < 198 then (if x < 197 then 62 else 127) else (if x < 199 then 63 else 2175))
            else
              if x < 204 then
                (if x < 202 then (if x < 201 then 831 else 66431) else (if x < 203 then 2879 else 68479))
              else
                (if x < 206 then (if x < 205 then 575 else 895) else (if x < 207 then 2623 else 2943))
          else
            if x < 216 then
              if x < 212 then
                (if x < 210 then (if x < 209 then 262207 else 127) else (if x < 211 then 63 else 2175))
              else
                (if x < 214 then (if x < 213 then 63 else 63) else (if x < 215 then 262207 else 127))
            else
              if x < 220 then
                (if x < 218 then (if x < 217 then 575 else 895) else (if x < 219 then 831 else 2943))
              else
                (if x < 222 then (if x < 221 then 262719 else 639) else (if x < 223 then 575 else 895))
        else
          if x < 240 then
            if x < 232 then
              if x < 228 then
                (if x < 226 then (if x < 225 then 63 else 98367) else (if x < 227 then 127 else 98431))
              else
                (if x < 230 then (if x < 229 then 262207 else 32831) else (if x < 231 then 262271 else 32895))
            else
              if x < 236 then
                (if x < 234 then (if x < 233 then 262719 else 66111) else (if x < 235 then 575 else 66175))
              else
                (if x < 238 then (if x < 237 then 393791 else 575) else (if x < 239 then 262719 else 639))
          else
            if x < 248 then
              if x < 244 then
                (if x < 242 then (if x < 241 then 262207 else 32831) else (if x < 243 then 262271 else 32895))
              else
                (if x < 246 then (if x < 245 then 262335 else 32959) else (if x < 247 then 262399 else 33023))
            else
              if x < 252 then
                (if x < 250 then (if x < 249 then 393791 else 575) else (if x < 251 then 262719 else 639))
              else
                (if x < 254 then (if x < 253 then 393919 else 703) else (if x < 255 then 262847 else 767))
  else
    if x < 384 then
      if x < 320 then
        if x < 288 then
          if x < 272 then
            if x < 264 then
              if x < 260 then
                (if x < 258 then (if x < 257 then 54 else 39) else (if x < 259 then 62 else 47))
              else
                (if x < 262 then (if x < 261 then 62 else 47) else (if x < 263 then 8254 else 63))
            else
              if x < 268 then
                (if x < 266 then (if x < 265 then 8254 else 63) else (if x < 267 then 10302 else 2111))
              else
                (if x < 270 then (if x < 269 then 12350 else 8255) else (if x < 271 then 14398 else 10303))
          else
            if x < 280 then
              if x < 276 then
                (if x < 274 then (if x < 273 then 55 else 7) else (if x < 275 then 63 else 39))
              else
                (if x < 278 then (if x < 277 then 63 else 15) else (if x < 279 then 8255 else 47))
            else
              if x < 284 then
                (if x < 282 then (if x < 281 then 8255 else 55) else (if x < 283 then 10303 else 63))
              else
                (if x < 286 then (if x < 285 then 12351 else 63) else (if x < 287 then 14399 else 8255))
        else
          if x < 304 then
            if x < 296 then
              if x < 292 then
                (if x < 290 then (if x < 289 then 63 else 63) else (if x < 291 then 63 else 47))
              else
                (if x < 294 then (if x < 293 then 262207 else 47) else (if x < 295 then 63 else 32815))
            else
              if x < 300 then
                (if x < 298 then (if x < 297 then 270399 else 262719) else (if x < 299 then 8255 else 262207))
              else
                (if x < 302 then (if x < 301 then 274495 else 262207) else (if x < 303 then 12351 else 63))
          else
            if x < 312 then
              if x < 308 then
                (if x < 306 then (if x < 305 then 262207 else 47) else (if x < 307 then 63 else 32815))
              else
                (if x < 310 then (if x < 309 then 262335 else 175) else (if x < 311 then 191 else 32943))
            else
              if x < 316 then
                (if x < 314 then (if x < 313 then 274495 else 262207) else (if x < 315 then 12351 else 63))
              else
                (if x < 318 then (if x < 317 then 274623 else 262335) else (if x < 319 then 12479 else 191))
      else
        if x < 352 then
          if x < 336 then
            if x < 328 then
              if x < 324 then
                (if x < 322 then (if x < 321 then 575 else 65599) else (if x < 323 then 2623 else 67647))
              else
                (if x < 326 then (if x < 325 then 8767 else 63) else (if x < 327 then 10815 else 2111))
            else
              if x < 332 then
                (if x < 330 then (if x < 329 then 9023 else 66367) else (if x < 331 then 11071 else 68415))
              else
                (if x < 334 then (if x < 333 then 13119 else 831) else (if x < 335 then 15167 else 2879))
          else
            if x < 344 then
              if x < 340 then
                (if x < 338 then (if x < 337 then 8767 else 63) else (if x < 339 then 575 else 2111))
              else
                (if x < 342 then (if x < 341 then 270911 else 262207) else (if x < 343 then 8767 else 63))
            else
              if x < 348 then
                (if x < 346 then (if x < 345 then 13119 else 831) else (if x < 347 then 9023 else 2879))
              else
                (if x < 350 then (if x < 349 then 275263 else 262975) else (if x < 351 then 13119 else 831))
        else
          if x < 368 then
            if x < 360 then
              if x < 356 then
                (if x < 354 then (if x < 353 then 393791 else 458815) else (if x < 355 then 262719 else 327743))
              else
                (if x < 358 then (if x < 357 then 401983 else 393279) else (if x < 359 then 270911 else 262207))
            else
              if x < 364 then
                (if x < 362 then (if x < 361 then 402239 else 459583) else (if x < 363 then 271167 else 328511))
              else
                (if x < 366 then (if x < 365 then 406335 else 394047) else (if x < 367 then 275263 else 262975))
          else
            if x < 376 then
              if x < 372 then
                (if x < 370 then (if x < 369 then 401983 else 393279) else (if x < 371 then 270911 else 262207))
              else
                (if x < 374 then (if x < 373 then 402111 else 393407) else (if x < 375 then 271039 else 262335))
            else
              if x < 380 then
                (if x < 378 then (if x < 377 then 406335 else 394047) else (if x < 379 then 275263 else 262975))
              else
                (if x < 382 then (if x < 381 then 406463 else 394175) else (if x < 383 then 275391 else 263103))
    else
      if x < 448 then
        if x < 416 then
          if x < 400 then
            if x < 392 then
              if x < 388 then
                (if x < 386 then (if x < 385 then 62 else 47) else (if x < 387 then 8254 else 63))
              else
                (if x < 390 then (if x < 389 then 8254 else 63) else (if x < 391 then 9278 else 1087))
            else
              if x < 396 then
                (if x < 394 then (if x < 393 then 9278 else 8255) else (if x < 395 then 11326 else 10303))
              else
                (if x < 398 then (if x < 397 then 13374 else 9279) else (if x < 399 then 15422 else 11327))
          else
            if x < 408 then
              if x < 404 then
                (if x < 402 then (if x < 401 then 63 else 39) else (if x < 403 then 8255 else 47))
              else
                (if x < 406 then (if x < 405 then 8255 else 47) else (if x < 407 then 9279 else 1071))
            else
              if x < 412 then
                (if x < 410 then (if x < 409 then 9279 else 63) else (if x < 411 then 11327 else 8255))
              else
                (if x < 414 then (if x < 413 then 13375 else 1087) else (if x < 415 then 15423 else 9279))
        else
          if x < 432 then
            if x < 424 then
              if x < 420 then
                (if x < 418 then (if x < 417 then 63 else 32831) else (if x < 419 then 63 else 32815))
              else
                (if x < 422 then (if x < 421 then 63 else 32815) else (if x < 423 then 1087 else 33839))
            else
              if x < 428 then
                (if x < 426 then (if x < 425 then 8255 else 575) else (if x < 427 then 9279 else 63))
              else
                (if x < 430 then (if x < 429 then 12351 else 63) else (if x < 431 then 13375 else 1087))
          else
            if x < 440 then
              if x < 436 then
                (if x < 434 then (if x < 433 then 63 else 32815) else (if x < 435 then 1087 else 33839))
              else
                (if x < 438 then (if x < 437 then 191 else 32943) else (if x < 439 then 1215 else 33967))
            else
              if x < 444 then
                (if x < 442 then (if x < 441 then 12351 else 63) else (if x < 443 then 13375 else 1087))
              else
                (if x < 446 then (if x < 445 then 12479 else 191) else (if x < 447 then 13503 else 1215))
      else
        if x < 480 then
          if x < 464 then
            if x < 456 then
              if x < 452 then
                (if x < 450 then (if x < 449 then 63 else 98367) else (if x < 451 then 575 else 65599))
              else
                (if x < 454 then (if x < 453 then 8255 else 32831) else (if x < 455 then 8767 else 63))
            else
              if x < 460 then
                (if x < 458 then (if x < 457 then 8767 else 66111) else (if x < 459 then 10815 else 68159))
              else
                (if x < 462 then (if x < 461 then 12863 else 575) else (if x < 463 then 14911 else 2623))
          else
            if x < 472 then
              if x < 468 then
                (if x < 466 then (if x < 465 then 8255 else 32831) else (if x < 467 then 63 else 63))
              else
                (if x < 470 then (if x < 469 then 270399 else 294975) else (if x < 471 then 8255 else 32831))
            else
              if x < 476 then
                (if x < 474 then (if x < 473 then 12863 else 575) else (if x < 475 then 8767 else 2623))
              else
                (if x < 478 then (if x < 477 then 275007 else 262719) else (if x < 479 then 12863 else 575))
        else
          if x < 496 then
            if x < 488 then
              if x < 484 then
                (if x < 482 then (if x < 481 then 393279 else 491583) else (if x < 483 then 262207 else 360511))
              else
                (if x < 486 then (if x < 485 then 401471 else 426047) else (if x < 487 then 270399 else 294975))
            else
              if x < 492 then
                (if x < 490 then (if x < 489 then 401983 else 459327) else (if x < 491 then 270911 else 328255))
              else
                (if x < 494 then (if x < 493 then 406079 else 393791) else (if x < 495 then 275007 else 262719))
          else
            if x < 504 then
              if x < 500 then
                (if x < 498 then (if x < 497 then 401471 else 426047) else (if x < 499 then 270399 else 294975))
              else
                (if x < 502 then (if x < 501 then 401599 else 426175) else (if x < 503 then 270527 else 295103))
            else
              if x < 508 then
                (if x < 506 then (if x < 505 then 406079 else 393791) else (if x < 507 then 275007 else 262719))
              else
                (if x < 510 then (if x < 509 then 406207 else 393919) else (if x < 511 then 275135 else 262847))

def capValS1 (x : Nat) : Nat :=
  if x < 256 then
    if x < 128 then
      if x < 64 then
        if x < 32 then
          if x < 16 then
            if x < 8 then
              if x < 4 then
                (if x < 2 then (if x < 1 then 2 else 67) else (if x < 3 then 6 else 71))
              else
                (if x < 6 then (if x < 5 then 6 else 71) else (if x < 7 then 14 else 79))
            else
              if x < 12 then
                (if x < 10 then (if x < 9 then 50 else 115) else (if x < 11 then 54 else 119))
              else
                (if x < 14 then (if x < 13 then 54 else 119) else (if x < 15 then 62 else 127))
          else
            if x < 24 then
              if x < 20 then
                (if x < 18 then (if x < 17 then 3 else 524355) else (if x < 19 then 7 else 67))
              else
                (if x < 22 then (if x < 21 then 7 else 524359) else (if x < 23 then 15 else 71))
            else
              if x < 28 then
                (if x < 26 then (if x < 25 then 51 else 99) else (if x < 27 then 55 else 103))
              else
                (if x < 30 then (if x < 29 then 55 else 103) else (if x < 31 then 63 else 111))
        else
          if x < 48 then
            if x < 40 then
              if x < 36 then
                (if x < 34 then (if x < 33 then 35 else 11) else (if x < 35 then 39 else 15))
              else
                (if x < 38 then (if x < 37 then 39 else 15) else (if x < 39 then 47 else 32783))
            else
              if x < 44 then
                (if x < 42 then (if x < 41 then 59 else 59) else (if x < 43 then 63 else 63))
              else
                (if x < 46 then (if x < 45 then 63 else 63) else (if x < 47 then 262207 else 32831))
          else
            if x < 56 then
              if x < 52 then
                (if x < 50 then (if x < 49 then 43 else 75) else (if x < 51 then 47 else 79))
              else
                (if x < 54 then (if x < 53 then 47 else 79) else (if x < 55 then 111 else 32847))
            else
              if x < 60 then
                (if x < 58 then (if x < 57 then 262203 else 123) else (if x < 59 then 262207 else 127))
              else
                (if x < 62 then (if x < 61 then 262207 else 127) else (if x < 63 then 63 else 32895))
      else
        if x < 96 then
          if x < 80 then
            if x < 72 then
              if x < 68 then
                (if x < 66 then (if x < 65 then 51 else 65651) else (if x < 67 then 55 else 65655))
              else
                (if x < 70 then (if x < 69 then 55 else 65655) else (if x < 71 then 63 else 119))
            else
              if x < 76 then
                (if x < 74 then (if x < 73 then 567 else 66167) else (if x < 75 then 823 else 66423))
              else
                (if x < 78 then (if x < 77 then 575 else 631) else (if x < 79 then 831 else 887))
          else
            if x < 88 then
              if x < 84 then
                (if x < 82 then (if x < 81 then 59 else 115) else (if x < 83 then 63 else 119))
              else
                (if x < 86 then (if x < 85 then 63 else 119) else (if x < 87 then 262207 else 127))
            else
              if x < 92 then
                (if x < 90 then (if x < 89 then 575 else 631) else (if x < 91 then 831 else 887))
              else
                (if x < 94 then (if x < 93 then 262719 else 639) else (if x < 95 then 575 else 631))
        else
          if x < 112 then
            if x < 104 then
              if x < 100 then
                (if x < 98 then (if x < 97 then 262203 else 65595) else (if x < 99 then 262207 else 65599))
              else
                (if x < 102 then (if x < 101 then 262207 else 65599) else (if x < 103 then 262271 else 63))
            else
              if x < 108 then
                (if x < 106 then (if x < 105 then 262719 else 66111) else (if x < 107 then 575 else 66175))
              else
                (if x < 110 then (if x < 109 then 393791 else 575) else (if x < 111 then 262719 else 639))
          else
            if x < 120 then
              if x < 116 then
                (if x < 114 then (if x < 113 then 393275 else 59) else (if x < 115 then 262203 else 63))
              else
                (if x < 118 then (if x < 117 then 393279 else 63) else (if x < 119 then 262207 else 127))
            else
              if x < 124 then
                (if x < 122 then (if x < 121 then 393791 else 575) else (if x < 123 then 262719 else 639))
              else
                (if x < 126 then (if x < 125 then 393919 else 703) else (if x < 127 then 262847 else 767))
    else
      if x < 192 then
        if x < 160 then
          if x < 144 then
            if x < 136 then
              if x < 132 then
                (if x < 130 then (if x < 129 then 10 else 75) else (if x < 131 then 14 else 79))
              else
                (if x < 134 then (if x < 133 then 14 else 79) else (if x < 135 then 1038 else 1103))
            else
              if x < 140 then
                (if x < 138 then (if x < 137 then 58 else 123) else (if x < 139 then 62 else 127))
              else
                (if x < 142 then (if x < 141 then 62 else 127) else (if x < 143 then 1086 else 1151))
          else
            if x < 152 then
              if x < 148 then
                (if x < 146 then (if x < 145 then 11 else 67) else (if x < 147 then 15 else 71))
              else
                (if x < 150 then (if x < 149 then 15 else 71) else (if x < 151 then 1039 else 79))
            else
              if x < 156 then
                (if x < 154 then (if x < 153 then 59 else 107) else (if x < 155 then 63 else 111))
              else
                (if x < 158 then (if x < 157 then 63 else 111) else (if x < 159 then 1087 else 1135))
        else
          if x < 176 then
            if x < 168 then
              if x < 164 then
                (if x < 162 then (if x < 161 then 43 else 32779) else (if x < 163 then 47 else 32783))
              else
                (if x < 166 then (if x < 165 then 47 else 32783) else (if x < 167 then 1071 else 33807))
            else
              if x < 172 then
                (if x < 170 then (if x < 169 then 58 else 32827) else (if x < 171 then 62 else 32831))
              else
                (if x < 174 then (if x < 173 then 59 else 32831) else (if x < 175 then 63 else 33855))
          else
            if x < 184 then
              if x < 180 then
                (if x < 178 then (if x < 177 then 107 else 32843) else (if x < 179 then 111 else 32847))
              else
                (if x < 182 then (if x < 181 then 111 else 32847) else (if x < 183 then 1135 else 33871))
            else
              if x < 188 then
                (if x < 186 then (if x < 185 then 59 else 32891) else (if x < 187 then 63 else 32895))
              else
                (if x < 190 then (if x < 189 then 63 else 32895) else (if x < 191 then 1087 else 33919))
      else
        if x < 224 then
          if x < 208 then
            if x < 200 then
              if x < 196 then
                (if x < 194 then (if x < 193 then 59 else 65659) else (if x < 195 then 63 else 65663))
              else
                (if x < 198 then (if x < 197 then 63 else 65663) else (if x < 199 then 47 else 127))
            else
              if x < 204 then
                (if x < 202 then (if x < 201 then 575 else 66175) else (if x < 203 then 831 else 66431))
              else
                (if x < 206 then (if x < 205 then 571 else 639) else (if x < 207 then 575 else 895))
          else
            if x < 216 then
              if x < 212 then
                (if x < 210 then (if x < 209 then 63 else 123) else (if x < 211 then 262207 else 127))
              else
                (if x < 214 then (if x < 213 then 47 else 127) else (if x < 215 then 262191 else 111))
            else
              if x < 220 then
                (if x < 218 then (if x < 217 then 262719 else 639) else (if x < 219 then 575 else 895))
              else
                (if x < 222 then (if x < 221 then 575 else 639) else (if x < 223 then 559 else 639))
        else
          if x < 240 then
            if x < 232 then
              if x < 228 then
                (if x < 226 then (if x < 225 then 59 else 98363) else (if x < 227 then 63 else 98367))
              else
                (if x < 230 then (if x < 229 then 63 else 98367) else (if x < 231 then 127 else 32831))
            else
              if x < 236 then
                (if x < 234 then (if x < 233 then 575 else 98879) else (if x < 235 then 571 else 66111))
              else
                (if x < 238 then (if x < 237 then 262719 else 66111) else (if x < 239 then 575 else 575))
          else
            if x < 248 then
              if x < 244 then
                (if x < 242 then (if x < 241 then 262203 else 32827) else (if x < 243 then 262207 else 32831))
              else
                (if x < 246 then (if x < 245 then 262207 else 32831) else (if x < 247 then 262271 else 32895))
            else
              if x < 252 then
                (if x < 250 then (if x < 249 then 262719 else 33343) else (if x < 251 then 575 else 575))
              else
                (if x < 254 then (if x < 253 then 393791 else 575) else (if x < 255 then 262719 else 639))
  else
    if x < 384 then
      if x < 320 then
        if x < 288 then
          if x < 272 then
            if x < 264 then
              if x < 260 then
                (if x < 258 then (if x < 257 then 50 else 35) else (if x < 259 then 54 else 39))
              else
                (if x < 262 then (if x < 261 then 54 else 39) else (if x < 263 then 62 else 47))
            else
              if x < 268 then
                (if x < 266 then (if x < 265 then 62 else 55) else (if x < 267 then 8254 else 63))
              else
                (if x < 270 then (if x < 269 then 8254 else 63) else (if x < 271 then 10302 else 8255))
          else
            if x < 280 then
              if x < 276 then
                (if x < 274 then (if x < 273 then 51 else 3) else (if x < 275 then 55 else 35))
              else
                (if x < 278 then (if x < 277 then 55 else 7) else (if x < 279 then 63 else 39))
            else
              if x < 284 then
                (if x < 282 then (if x < 281 then 63 else 39) else (if x < 283 then 8255 else 47))
              else
                (if x < 286 then (if x < 285 then 8255 else 47) else (if x < 287 then 10303 else 8239))
        else
          if x < 304 then
            if x < 296 then
              if x < 292 then
                (if x < 290 then (if x < 289 then 55 else 59) else (if x < 291 then 63 else 63))
              else
                (if x < 294 then (if x < 293 then 262199 else 63) else (if x < 295 then 55 else 32831))
            else
              if x < 300 then
                (if x < 298 then (if x < 297 then 262207 else 575) else (if x < 299 then 63 else 262719))
              else
                (if x < 302 then (if x < 301 then 270399 else 262719) else (if x < 303 then 8255 else 575))
          else
            if x < 312 then
              if x < 308 then
                (if x < 306 then (if x < 305 then 63 else 43) else (if x < 307 then 8255 else 47))
              else
                (if x < 310 then (if x < 309 then 262207 else 47) else (if x < 311 then 63 else 32815))
            else
              if x < 316 then
                (if x < 314 then (if x < 313 then 270399 else 63) else (if x < 315 then 8255 else 575))
              else
                (if x < 318 then (if x < 317 then 270527 else 262207) else (if x < 319 then 8383 else 63))
      else
        if x < 352 then
          if x < 336 then
            if x < 328 then
              if x < 324 then
                (if x < 322 then (if x < 321 then 63 else 65595) else (if x < 323 then 575 else 65599))
              else
                (if x < 326 then (if x < 325 then 575 else 65599) else (if x < 327 then 8767 else 63))
            else
              if x < 332 then
                (if x < 330 then (if x < 329 then 831 else 66111) else (if x < 331 then 9023 else 66367))
              else
                (if x < 334 then (if x < 333 then 9023 else 575) else (if x < 335 then 11071 else 831))
          else
            if x < 344 then
              if x < 340 then
                (if x < 338 then (if x < 337 then 575 else 59) else (if x < 339 then 575 else 63))
              else
                (if x < 342 then (if x < 341 then 262719 else 63) else (if x < 343 then 575 else 575))
            else
              if x < 348 then
                (if x < 346 then (if x < 345 then 9023 else 575) else (if x < 347 then 8767 else 831))
              else
                (if x < 350 then (if x < 349 then 271167 else 262719) else (if x < 351 then 9023 else 575))
        else
          if x < 368 then
            if x < 360 then
              if x < 356 then
                (if x < 354 then (if x < 353 then 393279 else 458811) else (if x < 355 then 393791 else 458815))
              else
                (if x < 358 then (if x < 357 then 393791 else 458815) else (if x < 359 then 262719 else 327743))
            else
              if x < 364 then
                (if x < 362 then (if x < 361 then 394047 else 459327) else (if x < 363 then 262975 else 328255))
              else
                (if x < 366 then (if x < 365 then 402239 else 393791) else (if x < 367 then 271167 else 262719))
          else
            if x < 376 then
              if x < 372 then
                (if x < 370 then (if x < 369 then 393791 else 393275) else (if x < 371 then 262719 else 393279))
              else
                (if x < 374 then (if x < 373 then 393919 else 393279) else (if x < 375 then 262847 else 262207))
            else
              if x < 380 then
                (if x < 378 then (if x < 377 then 402239 else 393791) else (if x < 379 then 271167 else 262719))
              else
                (if x < 382 then (if x < 381 then 402367 else 393919) else (if x < 383 then 271295 else 262847))
    else
      if x < 448 then
        if x < 416 then
          if x < 400 then
            if x < 392 then
              if x < 388 then
                (if x < 386 then (if x < 385 then 58 else 43) else (if x < 387 then 62 else 47))
              else
                (if x < 390 then (if x < 389 then 62 else 47) else (if x < 391 then 1086 else 1071))
            else
              if x < 396 then
                (if x < 394 then (if x < 393 then 8254 else 63) else (if x < 395 then 9278 else 8255))
              else
                (if x < 398 then (if x < 397 then 9278 else 1087) else (if x < 399 then 11326 else 9279))
          else
            if x < 408 then
              if x < 404 then
                (if x < 402 then (if x < 401 then 59 else 35) else (if x < 403 then 63 else 39))
              else
                (if x < 406 then (if x < 405 then 63 else 39) else (if x < 407 then 1087 else 47))
            else
              if x < 412 then
                (if x < 410 then (if x < 409 then 8255 else 47) else (if x < 411 then 9279 else 8239))
              else
                (if x < 414 then (if x < 413 then 9279 else 1071) else (if x < 415 then 11327 else 9263))
        else
          if x < 432 then
            if x < 424 then
              if x < 420 then
                (if x < 418 then (if x < 417 then 63 else 32827) else (if x < 419 then 262207 else 32831))
              else
                (if x < 422 then (if x < 421 then 55 else 32831) else (if x < 423 then 63 else 33855))
            else
              if x < 428 then
                (if x < 426 then (if x < 425 then 63 else 33343) else (if x < 427 then 1087 else 575))
              else
                (if x < 430 then (if x < 429 then 8255 else 575) else (if x < 431 then 9279 else 1599))
          else
            if x < 440 then
              if x < 436 then
                (if x < 434 then (if x < 433 then 59 else 32811) else (if x < 435 then 63 else 32815))
              else
                (if x < 438 then (if x < 437 then 63 else 32815) else (if x < 439 then 1087 else 33839))
            else
              if x < 444 then
                (if x < 442 then (if x < 441 then 8255 else 32831) else (if x < 443 then 9279 else 63))
              else
                (if x < 446 then (if x < 445 then 8383 else 63) else (if x < 447 then 9407 else 1087))
      else
        if x < 480 then
          if x < 464 then
            if x < 456 then
              if x < 452 then
                (if x < 450 then (if x < 449 then 59 else 98363) else (if x < 451 then 63 else 98367))
              else
                (if x < 454 then (if x < 453 then 63 else 98367) else (if x < 455 then 8255 else 65599))
            else
              if x < 460 then
                (if x < 458 then (if x < 457 then 575 else 98879) else (if x < 459 then 8767 else 66111))
              else
                (if x < 462 then (if x < 461 then 8767 else 66111) else (if x < 463 then 10815 else 575))
          else
            if x < 472 then
              if x < 468 then
                (if x < 466 then (if x < 465 then 63 else 32827) else (if x < 467 then 63 else 32831))
              else
                (if x < 470 then (if x < 469 then 262207 else 32831) else (if x < 471 then 63 else 63))
            else
              if x < 476 then
                (if x < 474 then (if x < 473 then 8767 else 33343) else (if x < 475 then 575 else 575))
              else
                (if x < 478 then (if x < 477 then 270911 else 575) else (if x < 479 then 8767 else 8767))
        else
          if x < 496 then
            if x < 488 then
              if x < 484 then
                (if x < 482 then (if x < 481 then 393275 else 491579) else (if x < 483 then 393279 else 491583))
              else
                (if x < 486 then (if x < 485 then 393279 else 491583) else (if x < 487 then 262207 else 360511))
            else
              if x < 492 then
                (if x < 490 then (if x < 489 then 393791 else 492095) else (if x < 491 then 262719 else 459327))
              else
                (if x < 494 then (if x < 493 then 401983 else 459327) else (if x < 495 then 270911 else 328255))
          else
            if x < 504 then
              if x < 500 then
                (if x < 498 then (if x < 497 then 393279 else 426043) else (if x < 499 then 262207 else 426047))
              else
                (if x < 502 then (if x < 501 then 393407 else 426047) else (if x < 503 then 262335 else 294975))
            else
              if x < 508 then
                (if x < 506 then (if x < 505 then 401983 else 426559) else (if x < 507 then 270911 else 393791))
              else
                (if x < 510 then (if x < 509 then 402111 else 393791) else (if x < 511 then 271039 else 262719))

def capValS2 (x : Nat) : Nat :=
  if x < 256 then
    if x < 128 then
      if x < 64 then
        if x < 32 then
          if x < 16 then
            if x < 8 then
              if x < 4 then
                (if x < 2 then (if x < 1 then 4 else 7) else (if x < 3 then 36 else 39))
              else
                (if x < 6 then (if x < 5 then 12 else 15) else (if x < 7 then 44 else 47))
            else
              if x < 12 then
                (if x < 10 then (if x < 9 then 52 else 55) else (if x < 11 then 2100 else 2103))
              else
                (if x < 14 then (if x < 13 then 60 else 63) else (if x < 15 then 2108 else 2111))
          else
            if x < 24 then
              if x < 20 then
                (if x < 18 then (if x < 17 then 6 else 71) else (if x < 19 then 38 else 7))
              else
                (if x < 22 then (if x < 21 then 14 else 79) else (if x < 23 then 46 else 15))
            else
              if x < 28 then
                (if x < 26 then (if x < 25 then 54 else 119) else (if x < 27 then 2102 else 55))
              else
                (if x < 30 then (if x < 29 then 62 else 127) else (if x < 31 then 2110 else 63))
        else
          if x < 48 then
            if x < 40 then
              if x < 36 then
                (if x < 34 then (if x < 33 then 7 else 11) else (if x < 35 then 39 else 15))
              else
                (if x < 38 then (if x < 37 then 15 else 15) else (if x < 39 then 47 else 32783))
            else
              if x < 44 then
                (if x < 42 then (if x < 41 then 55 else 59) else (if x < 43 then 2103 else 63))
              else
                (if x < 46 then (if x < 45 then 63 else 63) else (if x < 47 then 2111 else 32831))
          else
            if x < 56 then
              if x < 52 then
                (if x < 50 then (if x < 49 then 15 else 75) else (if x < 51 then 47 else 79))
              else
                (if x < 54 then (if x < 53 then 47 else 79) else (if x < 55 then 111 else 32847))
            else
              if x < 60 then
                (if x < 58 then (if x < 57 then 63 else 123) else (if x < 59 then 55 else 127))
              else
                (if x < 62 then (if x < 61 then 262207 else 127) else (if x < 63 then 63 else 32895))
      else
        if x < 96 then
          if x < 80 then
            if x < 72 then
              if x < 68 then
                (if x < 66 then (if x < 65 then 39 else 65591) else (if x < 67 then 55 else 67639))
              else
                (if x < 70 then (if x < 69 then 47 else 55) else (if x < 71 then 63 else 2103))
            else
              if x < 76 then
                (if x < 74 then (if x < 73 then 567 else 66167) else (if x < 75 then 2615 else 68215))
              else
                (if x < 78 then (if x < 77 then 575 else 631) else (if x < 79 then 2623 else 2679))
          else
            if x < 88 then
              if x < 84 then
                (if x < 82 then (if x < 81 then 47 else 55) else (if x < 83 then 63 else 2103))
              else
                (if x < 86 then (if x < 85 then 63 else 63) else (if x < 87 then 63 else 55))
            else
              if x < 92 then
                (if x < 90 then (if x < 89 then 575 else 631) else (if x < 91 then 2623 else 2679))
              else
                (if x < 94 then (if x < 93 then 831 else 639) else (if x < 95 then 575 else 631))
        else
          if x < 112 then
            if x < 104 then
              if x < 100 then
                (if x < 98 then (if x < 97 then 63 else 65595) else (if x < 99 then 127 else 65599))
              else
                (if x < 102 then (if x < 101 then 262207 else 65599) else (if x < 103 then 63 else 63))
            else
              if x < 108 then
                (if x < 106 then (if x < 105 then 262719 else 66111) else (if x < 107 then 575 else 66175))
              else
                (if x < 110 then (if x < 109 then 393791 else 575) else (if x < 111 then 262719 else 639))
          else
            if x < 120 then
              if x < 116 then
                (if x < 114 then (if x < 113 then 262207 else 59) else (if x < 115 then 63 else 63))
              else
                (if x < 118 then (if x < 117 then 393279 else 63) else (if x < 119 then 262207 else 127))
            else
              if x < 124 then
                (if x < 122 then (if x < 121 then 393791 else 575) else (if x < 123 then 262719 else 639))
              else
                (if x < 126 then (if x < 125 then 394047 else 831) else (if x < 127 then 262975 else 895))
    else
      if x < 192 then
        if x < 160 then
          if x < 144 then
            if x < 136 then
              if x < 132 then
                (if x < 130 then (if x < 129 then 12 else 15) else (if x < 131 then 44 else 47))
              else
                (if x < 134 then (if x < 133 then 44 else 47) else (if x < 135 then 1068 else 1071))
            else
              if x < 140 then
                (if x < 138 then (if x < 137 then 60 else 63) else (if x < 139 then 2108 else 2111))
              else
                (if x < 142 then (if x < 141 then 1084 else 1087) else (if x < 143 then 3132 else 3135))
          else
            if x < 152 then
              if x < 148 then
                (if x < 146 then (if x < 145 then 14 else 79) else (if x < 147 then 46 else 15))
              else
                (if x < 150 then (if x < 149 then 46 else 15) else (if x < 151 then 1070 else 1039))
            else
              if x < 156 then
                (if x < 154 then (if x < 153 then 62 else 127) else (if x < 155 then 2110 else 63))
              else
                (if x < 158 then (if x < 157 then 1086 else 63) else (if x < 159 then 3134 else 1087))
        else
          if x < 176 then
            if x < 168 then
              if x < 164 then
                (if x < 162 then (if x < 161 then 15 else 32779) else (if x < 163 then 47 else 32783))
              else
                (if x < 166 then (if x < 165 then 47 else 32783) else (if x < 167 then 1071 else 33807))
            else
              if x < 172 then
                (if x < 170 then (if x < 169 then 63 else 32827) else (if x < 171 then 2111 else 32831))
              else
                (if x < 174 then (if x < 173 then 1087 else 32831) else (if x < 175 then 3135 else 33855))
          else
            if x < 184 then
              if x < 180 then
                (if x < 178 then (if x < 177 then 79 else 32843) else (if x < 179 then 111 else 32847))
              else
                (if x < 182 then (if x < 181 then 111 else 32847) else (if x < 183 then 1135 else 33871))
            else
              if x < 188 then
                (if x < 186 then (if x < 185 then 127 else 32891) else (if x < 187 then 63 else 32895))
              else
                (if x < 190 then (if x < 189 then 63 else 32895) else (if x < 191 then 1087 else 33919))
      else
        if x < 224 then
          if x < 208 then
            if x < 200 then
              if x < 196 then
                (if x < 194 then (if x < 193 then 47 else 65599) else (if x < 195 then 63 else 67647))
              else
                (if x < 198 then (if x < 197 then 46 else 63) else (if x < 199 then 47 else 2111))
            else
              if x < 204 then
                (if x < 202 then (if x < 201 then 575 else 66175) else (if x < 203 then 2623 else 68223))
              else
                (if x < 206 then (if x < 205 then 63 else 639) else (if x < 207 then 2111 else 2687))
          else
            if x < 216 then
              if x < 212 then
                (if x < 210 then (if x < 209 then 63 else 63) else (if x < 211 then 2111 else 2111))
              else
                (if x < 214 then (if x < 213 then 62 else 63) else (if x < 215 then 63 else 63))
            else
              if x < 220 then
                (if x < 218 then (if x < 217 then 262719 else 639) else (if x < 219 then 575 else 2687))
              else
                (if x < 222 then (if x < 221 then 575 else 127) else (if x < 223 then 63 else 639))
        else
          if x < 240 then
            if x < 232 then
              if x < 228 then
                (if x < 226 then (if x < 225 then 32831 else 98363) else (if x < 227 then 32895 else 98367))
              else
                (if x < 230 then (if x < 229 then 63 else 98367) else (if x < 231 then 127 else 32831))
            else
              if x < 236 then
                (if x < 234 then (if x < 233 then 262207 else 65599) else (if x < 235 then 63 else 65663))
              else
                (if x < 238 then (if x < 237 then 393279 else 63) else (if x < 239 then 262207 else 127))
          else
            if x < 248 then
              if x < 244 then
                (if x < 242 then (if x < 241 then 63 else 32827) else (if x < 243 then 127 else 32831))
              else
                (if x < 246 then (if x < 245 then 262207 else 32831) else (if x < 247 then 262271 else 32895))
            else
              if x < 252 then
                (if x < 250 then (if x < 249 then 393279 else 63) else (if x < 251 then 262207 else 127))
              else
                (if x < 254 then (if x < 253 then 393791 else 575) else (if x < 255 then 262719 else 639))
  else
    if x < 384 then
      if x < 320 then
        if x < 288 then
          if x < 272 then
            if x < 264 then
              if x < 260 then
                (if x < 258 then (if x < 257 then 52 else 55) else (if x < 259 then 60 else 63))
              else
                (if x < 262 then (if x < 261 then 60 else 63) else (if x < 263 then 8252 else 8255))
            else
              if x < 268 then
                (if x < 266 then (if x < 265 then 8252 else 8255) else (if x < 267 then 10300 else 10303))
              else
                (if x < 270 then (if x < 269 then 12348 else 8254) else (if x < 271 then 14396 else 10302))
          else
            if x < 280 then
              if x < 276 then
                (if x < 274 then (if x < 273 then 54 else 39) else (if x < 275 then 62 else 47))
              else
                (if x < 278 then (if x < 277 then 62 else 47) else (if x < 279 then 8254 else 63))
            else
              if x < 284 then
                (if x < 282 then (if x < 281 then 8254 else 63) else (if x < 283 then 10302 else 8255))
              else
                (if x < 286 then (if x < 285 then 12350 else 8255) else (if x < 287 then 14398 else 8254))
        else
          if x < 304 then
            if x < 296 then
              if x < 292 then
                (if x < 290 then (if x < 289 then 55 else 59) else (if x < 291 then 63 else 63))
              else
                (if x < 294 then (if x < 293 then 63 else 63) else (if x < 295 then 8255 else 32831))
            else
              if x < 300 then
                (if x < 298 then (if x < 297 then 8255 else 575) else (if x < 299 then 10303 else 63))
              else
                (if x < 302 then (if x < 301 then 12351 else 63) else (if x < 303 then 14399 else 8255))
          else
            if x < 312 then
              if x < 308 then
                (if x < 306 then (if x < 305 then 63 else 43) else (if x < 307 then 63 else 47))
              else
                (if x < 310 then (if x < 309 then 262207 else 47) else (if x < 311 then 63 else 32815))
            else
              if x < 316 then
                (if x < 314 then (if x < 313 then 270399 else 63) else (if x < 315 then 8255 else 63))
              else
                (if x < 318 then (if x < 317 then 274495 else 262207) else (if x < 319 then 12351 else 63))
      else
        if x < 352 then
          if x < 336 then
            if x < 328 then
              if x < 324 then
                (if x < 322 then (if x < 321 then 63 else 65595) else (if x < 323 then 575 else 65599))
              else
                (if x < 326 then (if x < 325 then 8255 else 65599) else (if x < 327 then 8767 else 63))
            else
              if x < 332 then
                (if x < 330 then (if x < 329 then 8767 else 66111) else (if x < 331 then 10815 else 68159))
              else
                (if x < 334 then (if x < 333 then 12863 else 575) else (if x < 335 then 14911 else 2623))
          else
            if x < 344 then
              if x < 340 then
                (if x < 338 then (if x < 337 then 575 else 59) else (if x < 339 then 262719 else 63))
              else
                (if x < 342 then (if x < 341 then 8767 else 63) else (if x < 343 then 575 else 575))
            else
              if x < 348 then
                (if x < 346 then (if x < 345 then 9023 else 575) else (if x < 347 then 8767 else 2623))
              else
                (if x < 350 then (if x < 349 then 13119 else 831) else (if x < 351 then 12863 else 575))
        else
          if x < 368 then
            if x < 360 then
              if x < 356 then
                (if x < 354 then (if x < 353 then 393279 else 458811) else (if x < 355 then 262207 else 458815))
              else
                (if x < 358 then (if x < 357 then 401471 else 458815) else (if x < 359 then 270399 else 327743))
            else
              if x < 364 then
                (if x < 362 then (if x < 361 then 401983 else 459327) else (if x < 363 then 270911 else 328255))
              else
                (if x < 366 then (if x < 365 then 406079 else 393791) else (if x < 367 then 275007 else 262719))
          else
            if x < 376 then
              if x < 372 then
                (if x < 370 then (if x < 369 then 393791 else 393275) else (if x < 371 then 262719 else 393279))
              else
                (if x < 374 then (if x < 373 then 401983 else 393279) else (if x < 375 then 270911 else 262207))
            else
              if x < 380 then
                (if x < 378 then (if x < 377 then 402239 else 393791) else (if x < 379 then 271167 else 262719))
              else
                (if x < 382 then (if x < 381 then 406335 else 394047) else (if x < 383 then 275263 else 262975))
    else
      if x < 448 then
        if x < 416 then
          if x < 400 then
            if x < 392 then
              if x < 388 then
                (if x < 386 then (if x < 385 then 60 else 63) else (if x < 387 then 8252 else 8255))
              else
                (if x < 390 then (if x < 389 then 8252 else 8255) else (if x < 391 then 9276 else 9279))
            else
              if x < 396 then
                (if x < 394 then (if x < 393 then 9276 else 9279) else (if x < 395 then 11324 else 11327))
              else
                (if x < 398 then (if x < 397 then 13372 else 9278) else (if x < 399 then 15420 else 11326))
          else
            if x < 408 then
              if x < 404 then
                (if x < 402 then (if x < 401 then 62 else 47) else (if x < 403 then 8254 else 63))
              else
                (if x < 406 then (if x < 405 then 8254 else 63) else (if x < 407 then 9278 else 1087))
            else
              if x < 412 then
                (if x < 410 then (if x < 409 then 9278 else 1087) else (if x < 411 then 11326 else 9279))
              else
                (if x < 414 then (if x < 413 then 13374 else 9279) else (if x < 415 then 15422 else 9278))
        else
          if x < 432 then
            if x < 424 then
              if x < 420 then
                (if x < 418 then (if x < 417 then 63 else 32827) else (if x < 419 then 8255 else 32831))
              else
                (if x < 422 then (if x < 421 then 8255 else 32831) else (if x < 423 then 9279 else 33855))
            else
              if x < 428 then
                (if x < 426 then (if x < 425 then 9279 else 63) else (if x < 427 then 11327 else 1087))
              else
                (if x < 430 then (if x < 429 then 13375 else 8255) else (if x < 431 then 15423 else 9279))
          else
            if x < 440 then
              if x < 436 then
                (if x < 434 then (if x < 433 then 47 else 32811) else (if x < 435 then 63 else 32815))
              else
                (if x < 438 then (if x < 437 then 63 else 32815) else (if x < 439 then 1087 else 33839))
            else
              if x < 444 then
                (if x < 442 then (if x < 441 then 8255 else 32831) else (if x < 443 then 9279 else 63))
              else
                (if x < 446 then (if x < 445 then 12351 else 63) else (if x < 447 then 13375 else 1087))
      else
        if x < 480 then
          if x < 464 then
            if x < 456 then
              if x < 452 then
                (if x < 450 then (if x < 449 then 32831 else 98363) else (if x < 451 then 63 else 98367))
              else
                (if x < 454 then (if x < 453 then 63 else 98367) else (if x < 455 then 8255 else 65599))
            else
              if x < 460 then
                (if x < 458 then (if x < 457 then 8255 else 65599) else (if x < 459 then 10303 else 67647))
              else
                (if x < 462 then (if x < 461 then 12351 else 63) else (if x < 463 then 14399 else 2111))
          else
            if x < 472 then
              if x < 468 then
                (if x < 466 then (if x < 465 then 63 else 32827) else (if x < 467 then 575 else 32831))
              else
                (if x < 470 then (if x < 469 then 8255 else 32831) else (if x < 471 then 8767 else 63))
            else
              if x < 476 then
                (if x < 474 then (if x < 473 then 8767 else 63) else (if x < 475 then 8255 else 2111))
              else
                (if x < 478 then (if x < 477 then 12863 else 575) else (if x < 479 then 12351 else 63))
        else
          if x < 496 then
            if x < 488 then
              if x < 484 then
                (if x < 482 then (if x < 481 then 426047 else 491579) else (if x < 483 then 294975 else 491583))
              else
                (if x < 486 then (if x < 485 then 393279 else 491583) else (if x < 487 then 262207 else 360511))
            else
              if x < 492 then
                (if x < 490 then (if x < 489 then 401471 else 458815) else (if x < 491 then 270399 else 327743))
              else
                (if x < 494 then (if x < 493 then 405567 else 393279) else (if x < 495 then 274495 else 262207))
          else
            if x < 504 then
              if x < 500 then
                (if x < 498 then (if x < 497 then 393279 else 426043) else (if x < 499 then 262207 else 426047))
              else
                (if x < 502 then (if x < 501 then 401471 else 426047) else (if x < 503 then 270399 else 294975))
            else
              if x < 508 then
                (if x < 506 then (if x < 505 then 401983 else 393279) else (if x < 507 then 270911 else 262207))
              else
                (if x < 510 then (if x < 509 then 406079 else 393791) else (if x < 511 then 275007 else 262719))

def capValS3 (x : Nat) : Nat :=
  if x < 256 then
    if x < 128 then
      if x < 64 then
        if x < 32 then
          if x < 16 then
            if x < 8 then
              if x < 4 then
                (if x < 2 then (if x < 1 then 2 else 7) else (if x < 3 then 6 else 71))
              else
                (if x < 6 then (if x < 5 then 6 else 15) else (if x < 7 then 14 else 79))
            else
              if x < 12 then
                (if x < 10 then (if x < 9 then 50 else 55) else (if x < 11 then 54 else 119))
              else
                (if x < 14 then (if x < 13 then 54 else 63) else (if x < 15 then 62 else 127))
          else
            if x < 24 then
              if x < 20 then
                (if x < 18 then (if x < 17 then 3 else 71) else (if x < 19 then 7 else 79))
              else
                (if x < 22 then (if x < 21 then 7 else 79) else (if x < 23 then 15 else 1103))
            else
              if x < 28 then
                (if x < 26 then (if x < 25 then 51 else 119) else (if x < 27 then 55 else 103))
              else
                (if x < 30 then (if x < 29 then 55 else 127) else (if x < 31 then 63 else 111))
        else
          if x < 48 then
            if x < 40 then
              if x < 36 then
                (if x < 34 then (if x < 33 then 7 else 32783) else (if x < 35 then 15 else 32847))
              else
                (if x < 38 then (if x < 37 then 15 else 32847) else (if x < 39 then 79 else 33871))
            else
              if x < 44 then
                (if x < 42 then (if x < 41 then 55 else 47) else (if x < 43 then 63 else 111))
              else
                (if x < 46 then (if x < 45 then 63 else 111) else (if x < 47 then 127 else 32879))
          else
            if x < 56 then
              if x < 52 then
                (if x < 50 then (if x < 49 then 15 else 32847) else (if x < 51 then 79 else 33871))
              else
                (if x < 54 then (if x < 53 then 143 else 32975) else (if x < 55 then 207 else 33999))
            else
              if x < 60 then
                (if x < 58 then (if x < 57 then 63 else 111) else (if x < 59 then 127 else 32879))
              else
                (if x < 62 then (if x < 61 then 191 else 239) else (if x < 63 then 255 else 33007))
      else
        if x < 96 then
          if x < 80 then
            if x < 72 then
              if x < 68 then
                (if x < 66 then (if x < 65 then 39 else 65591) else (if x < 67 then 55 else 65655))
              else
                (if x < 70 then (if x < 69 then 47 else 55) else (if x < 71 then 63 else 119))
            else
              if x < 76 then
                (if x < 74 then (if x < 73 then 567 else 66167) else (if x < 75 then 2615 else 68215))
              else
                (if x < 78 then (if x < 77 then 575 else 631) else (if x < 79 then 2623 else 2679))
          else
            if x < 88 then
              if x < 84 then
                (if x < 82 then (if x < 81 then 47 else 55) else (if x < 83 then 63 else 119))
              else
                (if x < 86 then (if x < 85 then 262191 else 63) else (if x < 87 then 262207 else 127))
            else
              if x < 92 then
                (if x < 90 then (if x < 89 then 575 else 631) else (if x < 91 then 2623 else 2679))
              else
                (if x < 94 then (if x < 93 then 262719 else 639) else (if x < 95 then 575 else 631))
        else
          if x < 112 then
            if x < 104 then
              if x < 100 then
                (if x < 98 then (if x < 97 then 63 else 98367) else (if x < 99 then 127 else 98431))
              else
                (if x < 102 then (if x < 101 then 262207 else 32831) else (if x < 103 then 262271 else 32895))
            else
              if x < 108 then
                (if x < 106 then (if x < 105 then 262719 else 66111) else (if x < 107 then 575 else 66175))
              else
                (if x < 110 then (if x < 109 then 393791 else 575) else (if x < 111 then 262719 else 639))
          else
            if x < 120 then
              if x < 116 then
                (if x < 114 then (if x < 113 then 262207 else 32831) else (if x < 115 then 262271 else 32895))
              else
                (if x < 118 then (if x < 117 then 262335 else 32959) else (if x < 119 then 262399 else 33023))
            else
              if x < 124 then
                (if x < 122 then (if x < 121 then 393791 else 575) else (if x < 123 then 262719 else 639))
              else
                (if x < 126 then (if x < 125 then 393919 else 703) else (if x < 127 then 262847 else 767))
    else
      if x < 192 then
        if x < 160 then
          if x < 144 then
            if x < 136 then
              if x < 132 then
                (if x < 130 then (if x < 129 then 10 else 15) else (if x < 131 then 14 else 79))
              else
                (if x < 134 then (if x < 133 then 14 else 79) else (if x < 135 then 1038 else 1103))
            else
              if x < 140 then
                (if x < 138 then (if x < 137 then 58 else 63) else (if x < 139 then 62 else 127))
              else
                (if x < 142 then (if x < 141 then 62 else 127) else (if x < 143 then 1086 else 1151))
          else
            if x < 152 then
              if x < 148 then
                (if x < 146 then (if x < 145 then 11 else 79) else (if x < 147 then 15 else 32847))
              else
                (if x < 150 then (if x < 149 then 15 else 32847) else (if x < 151 then 1039 else 33871))
            else
              if x < 156 then
                (if x < 154 then (if x < 153 then 59 else 127) else (if x < 155 then 63 else 111))
              else
                (if x < 158 then (if x < 157 then 63 else 111) else (if x < 159 then 1087 else 1135))
        else
          if x < 176 then
            if x < 168 then
              if x < 164 then
                (if x < 162 then (if x < 161 then 15 else 49167) else (if x < 163 then 79 else 49231))
              else
                (if x < 166 then (if x < 165 then 79 else 49231) else (if x < 167 then 1103 else 50255))
            else
              if x < 172 then
                (if x < 170 then (if x < 169 then 63 else 32815) else (if x < 171 then 127 else 32879))
              else
                (if x < 174 then (if x < 173 then 127 else 32879) else (if x < 175 then 1151 else 33903))
          else
            if x < 184 then
              if x < 180 then
                (if x < 178 then (if x < 177 then 79 else 49231) else (if x < 179 then 1103 else 50255))
              else
                (if x < 182 then (if x < 181 then 207 else 49359) else (if x < 183 then 1231 else 50383))
            else
              if x < 188 then
                (if x < 186 then (if x < 185 then 127 else 32879) else (if x < 187 then 1151 else 33903))
              else
                (if x < 190 then (if x < 189 then 255 else 33007) else (if x < 191 then 1279 else 34031))
      else
        if x < 224 then
          if x < 208 then
            if x < 200 then
              if x < 196 then
                (if x < 194 then (if x < 193 then 47 else 65599) else (if x < 195 then 63 else 65663))
              else
                (if x < 198 then (if x < 197 then 63 else 63) else (if x < 199 then 62 else 127))
            else
              if x < 204 then
                (if x < 202 then (if x < 201 then 575 else 66175) else (if x < 203 then 2623 else 68223))
              else
                (if x < 206 then (if x < 205 then 63 else 639) else (if x < 207 then 575 else 2687))
          else
            if x < 216 then
              if x < 212 then
                (if x < 210 then (if x < 209 then 63 else 63) else (if x < 211 then 59 else 127))
              else
                (if x < 214 then (if x < 213 then 47 else 32831) else (if x < 215 then 63 else 32895))
            else
              if x < 220 then
                (if x < 218 then (if x < 217 then 63 else 639) else (if x < 219 then 575 else 2687))
              else
                (if x < 222 then (if x < 221 then 262207 else 575) else (if x < 223 then 63 else 639))
        else
          if x < 240 then
            if x < 232 then
              if x < 228 then
                (if x < 226 then (if x < 225 then 32831 else 114751) else (if x < 227 then 32895 else 114815))
              else
                (if x < 230 then (if x < 229 then 63 else 49215) else (if x < 231 then 127 else 49279))
            else
              if x < 236 then
                (if x < 234 then (if x < 233 then 262207 else 65599) else (if x < 235 then 63 else 65663))
              else
                (if x < 238 then (if x < 237 then 393279 else 63) else (if x < 239 then 262207 else 127))
          else
            if x < 248 then
              if x < 244 then
                (if x < 242 then (if x < 241 then 63 else 49215) else (if x < 243 then 127 else 49279))
              else
                (if x < 246 then (if x < 245 then 191 else 49343) else (if x < 247 then 255 else 49407))
            else
              if x < 252 then
                (if x < 250 then (if x < 249 then 393279 else 63) else (if x < 251 then 262207 else 127))
              else
                (if x < 254 then (if x < 253 then 393407 else 191) else (if x < 255 then 262335 else 255))
  else
    if x < 384 then
      if x < 320 then
        if x < 288 then
          if x < 272 then
            if x < 264 then
              if x < 260 then
                (if x < 258 then (if x < 257 then 50 else 55) else (if x < 259 then 54 else 39))
              else
                (if x < 262 then (if x < 261 then 54 else 63) else (if x < 263 then 62 else 47))
            else
              if x < 268 then
                (if x < 266 then (if x < 265 then 62 else 8255) else (if x < 267 then 8254 else 63))
              else
                (if x < 270 then (if x < 269 then 8254 else 63) else (if x < 271 then 10302 else 8255))
          else
            if x < 280 then
              if x < 276 then
                (if x < 274 then (if x < 273 then 51 else 39) else (if x < 275 then 55 else 47))
              else
                (if x < 278 then (if x < 277 then 55 else 47) else (if x < 279 then 63 else 1071))
            else
              if x < 284 then
                (if x < 282 then (if x < 281 then 63 else 63) else (if x < 283 then 8255 else 55))
              else
                (if x < 286 then (if x < 285 then 8255 else 1087) else (if x < 287 then 10303 else 63))
        else
          if x < 304 then
            if x < 296 then
              if x < 292 then
                (if x < 290 then (if x < 289 then 55 else 32831) else (if x < 291 then 63 else 32815))
              else
                (if x < 294 then (if x < 293 then 63 else 32815) else (if x < 295 then 47 else 33839))
            else
              if x < 300 then
                (if x < 298 then (if x < 297 then 8255 else 262207) else (if x < 299 then 8255 else 63))
              else
                (if x < 302 then (if x < 301 then 270399 else 63) else (if x < 303 then 8255 else 47))
          else
            if x < 312 then
              if x < 308 then
                (if x < 306 then (if x < 305 then 63 else 32815) else (if x < 307 then 47 else 33839))
              else
                (if x < 310 then (if x < 309 then 191 else 32943) else (if x < 311 then 175 else 33967))
            else
              if x < 316 then
                (if x < 314 then (if x < 313 then 270399 else 63) else (if x < 315 then 8255 else 47))
              else
                (if x < 318 then (if x < 317 then 270527 else 191) else (if x < 319 then 8383 else 175))
      else
        if x < 352 then
          if x < 336 then
            if x < 328 then
              if x < 324 then
                (if x < 322 then (if x < 321 then 63 else 98367) else (if x < 323 then 575 else 65599))
              else
                (if x < 326 then (if x < 325 then 575 else 32831) else (if x < 327 then 2623 else 63))
            else
              if x < 332 then
                (if x < 330 then (if x < 329 then 8767 else 66111) else (if x < 331 then 10815 else 68159))
              else
                (if x < 334 then (if x < 333 then 9023 else 575) else (if x < 335 then 11071 else 2623))
          else
            if x < 344 then
              if x < 340 then
                (if x < 338 then (if x < 337 then 575 else 32831) else (if x < 339 then 262719 else 63))
              else
                (if x < 342 then (if x < 341 then 262719 else 294975) else (if x < 343 then 575 else 32831))
            else
              if x < 348 then
                (if x < 346 then (if x < 345 then 9023 else 575) else (if x < 347 then 8767 else 2623))
              else
                (if x < 350 then (if x < 349 then 271167 else 262719) else (if x < 351 then 9023 else 575))
        else
          if x < 368 then
            if x < 360 then
              if x < 356 then
                (if x < 354 then (if x < 353 then 393279 else 491583) else (if x < 355 then 262207 else 360511))
              else
                (if x < 358 then (if x < 357 then 393791 else 426047) else (if x < 359 then 262719 else 294975))
            else
              if x < 364 then
                (if x < 362 then (if x < 361 then 401983 else 459327) else (if x < 363 then 270911 else 328255))
              else
                (if x < 366 then (if x < 365 then 402239 else 393791) else (if x < 367 then 271167 else 262719))
          else
            if x < 376 then
              if x < 372 then
                (if x < 370 then (if x < 369 then 393791 else 426047) else (if x < 371 then 262719 else 294975))
              else
                (if x < 374 then (if x < 373 then 393919 else 426175) else (if x < 375 then 262847 else 295103))
            else
              if x < 380 then
                (if x < 378 then (if x < 377 then 402239 else 393791) else (if x < 379 then 271167 else 262719))
              else
                (if x < 382 then (if x < 381 then 402367 else 393919) else (if x < 383 then 271295 else 262847))
    else
      if x < 448 then
        if x < 416 then
          if x < 400 then
            if x < 392 then
              if x < 388 then
                (if x < 386 then (if x < 385 then 58 else 63) else (if x < 387 then 62 else 47))
              else
                (if x < 390 then (if x < 389 then 62 else 47) else (if x < 391 then 1086 else 1071))
            else
              if x < 396 then
                (if x < 394 then (if x < 393 then 8254 else 8255) else (if x < 395 then 9278 else 8255))
              else
                (if x < 398 then (if x < 397 then 9278 else 8255) else (if x < 399 then 11326 else 9279))
          else
            if x < 408 then
              if x < 404 then
                (if x < 402 then (if x < 401 then 59 else 47) else (if x < 403 then 63 else 32815))
              else
                (if x < 406 then (if x < 405 then 63 else 32815) else (if x < 407 then 1087 else 33839))
            else
              if x < 412 then
                (if x < 410 then (if x < 409 then 8255 else 63) else (if x < 411 then 9279 else 63))
              else
                (if x < 414 then (if x < 413 then 9279 else 63) else (if x < 415 then 11327 else 1087))
        else
          if x < 432 then
            if x < 424 then
              if x < 420 then
                (if x < 418 then (if x < 417 then 63 else 49215) else (if x < 419 then 47 else 49199))
              else
                (if x < 422 then (if x < 421 then 47 else 49199) else (if x < 423 then 1071 else 50223))
            else
              if x < 428 then
                (if x < 426 then (if x < 425 then 8767 else 63) else (if x < 427 then 8255 else 47))
              else
                (if x < 430 then (if x < 429 then 8255 else 47) else (if x < 431 then 9279 else 1071))
          else
            if x < 440 then
              if x < 436 then
                (if x < 434 then (if x < 433 then 47 else 49199) else (if x < 435 then 1071 else 50223))
              else
                (if x < 438 then (if x < 437 then 175 else 49327) else (if x < 439 then 1199 else 50351))
            else
              if x < 444 then
                (if x < 442 then (if x < 441 then 8255 else 47) else (if x < 443 then 9279 else 1071))
              else
                (if x < 446 then (if x < 445 then 8383 else 175) else (if x < 447 then 9407 else 1199))
      else
        if x < 480 then
          if x < 464 then
            if x < 456 then
              if x < 452 then
                (if x < 450 then (if x < 449 then 32831 else 114751) else (if x < 451 then 63 else 98367))
              else
                (if x < 454 then (if x < 453 then 63 else 49215) else (if x < 455 then 575 else 32831))
            else
              if x < 460 then
                (if x < 458 then (if x < 457 then 575 else 65599) else (if x < 459 then 8767 else 66111))
              else
                (if x < 462 then (if x < 461 then 8767 else 63) else (if x < 463 then 10815 else 575))
          else
            if x < 472 then
              if x < 468 then
                (if x < 466 then (if x < 465 then 63 else 49215) else (if x < 467 then 262207 else 32831))
              else
                (if x < 470 then (if x < 469 then 262207 else 311359) else (if x < 471 then 63 else 294975))
            else
              if x < 476 then
                (if x < 474 then (if x < 473 then 8767 else 63) else (if x < 475 then 575 else 575))
              else
                (if x < 478 then (if x < 477 then 270911 else 262207) else (if x < 479 then 8767 else 63))
        else
          if x < 496 then
            if x < 488 then
              if x < 484 then
                (if x < 482 then (if x < 481 then 426047 else 507967) else (if x < 483 then 294975 else 376895))
              else
                (if x < 486 then (if x < 485 then 393279 else 442431) else (if x < 487 then 262207 else 311359))
            else
              if x < 492 then
                (if x < 490 then (if x < 489 then 393791 else 458815) else (if x < 491 then 262719 else 327743))
              else
                (if x < 494 then (if x < 493 then 401983 else 393279) else (if x < 495 then 270911 else 262207))
          else
            if x < 504 then
              if x < 500 then
                (if x < 498 then (if x < 497 then 393279 else 442431) else (if x < 499 then 262207 else 311359))
              else
                (if x < 502 then (if x < 501 then 393407 else 442559) else (if x < 503 then 262335 else 311487))
            else
              if x < 508 then
                (if x < 506 then (if x < 505 then 401983 else 393279) else (if x < 507 then 270911 else 262207))
              else
                (if x < 510 then (if x < 509 then 402111 else 393407) else (if x < 511 then 271039 else 262335))

def capValS4 (x : Nat) : Nat :=
  if x < 256 then
    if x < 128 then
      if x < 64 then
        if x < 32 then
          if x < 16 then
            if x < 8 then
              if x < 4 then
                (if x < 2 then (if x < 1 then 0 else 3) else (if x < 3 then 4 else 7))
              else
                (if x < 6 then (if x < 5 then 4 else 7) else (if x < 7 then 12 else 15))
            else
              if x < 12 then
                (if x < 10 then (if x < 9 then 48 else 51) else (if x < 11 then 52 else 55))
              else
                (if x < 14 then (if x < 13 then 52 else 55) else (if x < 15 then 60 else 63))
          else
            if x < 24 then
              if x < 20 then
                (if x < 18 then (if x < 17 then 2 else 67) else (if x < 19 then 6 else 71))
              else
                (if x < 22 then (if x < 21 then 6 else 71) else (if x < 23 then 14 else 79))
            else
              if x < 28 then
                (if x < 26 then (if x < 25 then 50 else 115) else (if x < 27 then 54 else 119))
              else
                (if x < 30 then (if x < 29 then 54 else 119) else (if x < 31 then 62 else 127))
        else
          if x < 48 then
            if x < 40 then
              if x < 36 then
                (if x < 34 then (if x < 33 then 3 else 32779) else (if x < 35 then 7 else 32783))
              else
                (if x < 38 then (if x < 37 then 7 else 32783) else (if x < 39 then 15 else 33807))
            else
              if x < 44 then
                (if x < 42 then (if x < 41 then 51 else 43) else (if x < 43 then 55 else 47))
              else
                (if x < 46 then (if x < 45 then 55 else 47) else (if x < 47 then 63 else 32815))
          else
            if x < 56 then
              if x < 52 then
                (if x < 50 then (if x < 49 then 11 else 32843) else (if x < 51 then 15 else 32847))
              else
                (if x < 54 then (if x < 53 then 15 else 32847) else (if x < 55 then 79 else 33871))
            else
              if x < 60 then
                (if x < 58 then (if x < 57 then 59 else 107) else (if x < 59 then 63 else 111))
              else
                (if x < 62 then (if x < 61 then 63 else 111) else (if x < 63 then 127 else 32879))
      else
        if x < 96 then
          if x < 80 then
            if x < 72 then
              if x < 68 then
                (if x < 66 then (if x < 65 then 35 else 65587) else (if x < 67 then 39 else 65591))
              else
                (if x < 70 then (if x < 69 then 39 else 65591) else (if x < 71 then 47 else 55))
            else
              if x < 76 then
                (if x < 74 then (if x < 73 then 55 else 66103) else (if x < 75 then 567 else 66167))
              else
                (if x < 78 then (if x < 77 then 63 else 567) else (if x < 79 then 575 else 631))
          else
            if x < 88 then
              if x < 84 then
                (if x < 82 then (if x < 81 then 43 else 51) else (if x < 83 then 47 else 55))
              else
                (if x < 86 then (if x < 85 then 47 else 55) else (if x < 87 then 63 else 63))
            else
              if x < 92 then
                (if x < 90 then (if x < 89 then 63 else 567) else (if x < 91 then 575 else 631))
              else
                (if x < 94 then (if x < 93 then 575 else 631) else (if x < 95 then 567 else 119))
        else
          if x < 112 then
            if x < 104 then
              if x < 100 then
                (if x < 98 then (if x < 97 then 59 else 98363) else (if x < 99 then 63 else 98367))
              else
                (if x < 102 then (if x < 101 then 63 else 98367) else (if x < 103 then 127 else 32831))
            else
              if x < 108 then
                (if x < 106 then (if x < 105 then 262207 else 65599) else (if x < 107 then 63 else 66111))
              else
                (if x < 110 then (if x < 109 then 262719 else 66111) else (if x < 111 then 575 else 575))
          else
            if x < 120 then
              if x < 116 then
                (if x < 114 then (if x < 113 then 262203 else 32827) else (if x < 115 then 262207 else 32831))
              else
                (if x < 118 then (if x < 117 then 262207 else 32831) else (if x < 119 then 262271 else 32895))
            else
              if x < 124 then
                (if x < 122 then (if x < 121 then 393279 else 63) else (if x < 123 then 262207 else 575))
              else
                (if x < 126 then (if x < 125 then 393791 else 575) else (if x < 127 then 262719 else 639))
    else
      if x < 192 then
        if x < 160 then
          if x < 144 then
            if x < 136 then
              if x < 132 then
                (if x < 130 then (if x < 129 then 8 else 11) else (if x < 131 then 12 else 15))
              else
                (if x < 134 then (if x < 133 then 12 else 15) else (if x < 135 then 1036 else 1039))
            else
              if x < 140 then
                (if x < 138 then (if x < 137 then 56 else 59) else (if x < 139 then 60 else 63))
              else
                (if x < 142 then (if x < 141 then 60 else 63) else (if x < 143 then 1084 else 1087))
          else
            if x < 152 then
              if x < 148 then
                (if x < 146 then (if x < 145 then 10 else 75) else (if x < 147 then 14 else 79))
              else
                (if x < 150 then (if x < 149 then 14 else 79) else (if x < 151 then 1038 else 1103))
            else
              if x < 156 then
                (if x < 154 then (if x < 153 then 58 else 123) else (if x < 155 then 62 else 127))
              else
                (if x < 158 then (if x < 157 then 62 else 127) else (if x < 159 then 1086 else 1151))
        else
          if x < 176 then
            if x < 168 then
              if x < 164 then
                (if x < 162 then (if x < 161 then 11 else 49163) else (if x < 163 then 15 else 49167))
              else
                (if x < 166 then (if x < 165 then 15 else 49167) else (if x < 167 then 1039 else 50191))
            else
              if x < 172 then
                (if x < 170 then (if x < 169 then 59 else 32811) else (if x < 171 then 63 else 32815))
              else
                (if x < 174 then (if x < 173 then 63 else 32815) else (if x < 175 then 1087 else 33839))
          else
            if x < 184 then
              if x < 180 then
                (if x < 178 then (if x < 177 then 75 else 49227) else (if x < 179 then 79 else 49231))
              else
                (if x < 182 then (if x < 181 then 79 else 49231) else (if x < 183 then 1103 else 50255))
            else
              if x < 188 then
                (if x < 186 then (if x < 185 then 123 else 32875) else (if x < 187 then 127 else 32879))
              else
                (if x < 190 then (if x < 189 then 127 else 32879) else (if x < 191 then 1151 else 33903))
      else
        if x < 224 then
          if x < 208 then
            if x < 200 then
              if x < 196 then
                (if x < 194 then (if x < 193 then 43 else 65595) else (if x < 195 then 47 else 65599))
              else
                (if x < 198 then (if x < 197 then 47 else 65599) else (if x < 199 then 46 else 63))
            else
              if x < 204 then
                (if x < 202 then (if x < 201 then 63 else 66111) else (if x < 203 then 575 else 66175))
              else
                (if x < 206 then (if x < 205 then 575 else 575) else (if x < 207 then 63 else 639))
          else
            if x < 216 then
              if x < 212 then
                (if x < 210 then (if x < 209 then 47 else 59) else (if x < 211 then 63 else 63))
              else
                (if x < 214 then (if x < 213 then 46 else 63) else (if x < 215 then 47 else 127))
            else
              if x < 220 then
                (if x < 218 then (if x < 217 then 262207 else 575) else (if x < 219 then 63 else 639))
              else
                (if x < 222 then (if x < 221 then 63 else 639) else (if x < 223 then 575 else 127))
        else
          if x < 240 then
            if x < 232 then
              if x < 228 then
                (if x < 226 then (if x < 225 then 32827 else 114747) else (if x < 227 then 32831 else 114751))
              else
                (if x < 230 then (if x < 229 then 32831 else 114751) else (if x < 231 then 63 else 49215))
            else
              if x < 236 then
                (if x < 234 then (if x < 233 then 63 else 98367) else (if x < 235 then 575 else 65599))
              else
                (if x < 238 then (if x < 237 then 262207 else 65599) else (if x < 239 then 63 else 63))
          else
            if x < 248 then
              if x < 244 then
                (if x < 242 then (if x < 241 then 59 else 49211) else (if x < 243 then 63 else 49215))
              else
                (if x < 246 then (if x < 245 then 63 else 49215) else (if x < 247 then 127 else 49279))
            else
              if x < 252 then
                (if x < 250 then (if x < 249 then 262207 else 32831) else (if x < 251 then 262719 else 63))
              else
                (if x < 254 then (if x < 253 then 393279 else 63) else (if x < 255 then 262207 else 127))
  else
    if x < 384 then
      if x < 320 then
        if x < 288 then
          if x < 272 then
            if x < 264 then
              if x < 260 then
                (if x < 258 then (if x < 257 then 48 else 51) else (if x < 259 then 52 else 55))
              else
                (if x < 262 then (if x < 261 then 52 else 55) else (if x < 263 then 60 else 63))
            else
              if x < 268 then
                (if x < 266 then (if x < 265 then 60 else 63) else (if x < 267 then 8252 else 8255))
              else
                (if x < 270 then (if x < 269 then 8252 else 8255) else (if x < 271 then 10300 else 8254))
          else
            if x < 280 then
              if x < 276 then
                (if x < 274 then (if x < 273 then 50 else 35) else (if x < 275 then 54 else 39))
              else
                (if x < 278 then (if x < 277 then 54 else 39) else (if x < 279 then 62 else 47))
            else
              if x < 284 then
                (if x < 282 then (if x < 281 then 62 else 55) else (if x < 283 then 8254 else 63))
              else
                (if x < 286 then (if x < 285 then 8254 else 63) else (if x < 287 then 10302 else 8255))
        else
          if x < 304 then
            if x < 296 then
              if x < 292 then
                (if x < 290 then (if x < 289 then 51 else 32827) else (if x < 291 then 55 else 32831))
              else
                (if x < 294 then (if x < 293 then 55 else 32831) else (if x < 295 then 63 else 33855))
            else
              if x < 300 then
                (if x < 298 then (if x < 297 then 63 else 63) else (if x < 299 then 8255 else 575))
              else
                (if x < 302 then (if x < 301 then 8255 else 575) else (if x < 303 then 10303 else 63))
          else
            if x < 312 then
              if x < 308 then
                (if x < 306 then (if x < 305 then 59 else 32811) else (if x < 307 then 63 else 32815))
              else
                (if x < 310 then (if x < 309 then 63 else 32815) else (if x < 311 then 47 else 33839))
            else
              if x < 316 then
                (if x < 314 then (if x < 313 then 262207 else 47) else (if x < 315 then 63 else 63))
              else
                (if x < 318 then (if x < 317 then 270399 else 63) else (if x < 319 then 8255 else 47))
      else
        if x < 352 then
          if x < 336 then
            if x < 328 then
              if x < 324 then
                (if x < 322 then (if x < 321 then 59 else 98363) else (if x < 323 then 63 else 98367))
              else
                (if x < 326 then (if x < 325 then 63 else 98367) else (if x < 327 then 575 else 65599))
            else
              if x < 332 then
                (if x < 330 then (if x < 329 then 575 else 65599) else (if x < 331 then 8767 else 66111))
              else
                (if x < 334 then (if x < 333 then 8767 else 66111) else (if x < 335 then 10815 else 575))
          else
            if x < 344 then
              if x < 340 then
                (if x < 338 then (if x < 337 then 571 else 32827) else (if x < 339 then 575 else 32831))
              else
                (if x < 342 then (if x < 341 then 575 else 32831) else (if x < 343 then 575 else 63))
            else
              if x < 348 then
                (if x < 346 then (if x < 345 then 831 else 63) else (if x < 347 then 575 else 575))
              else
                (if x < 350 then (if x < 349 then 9023 else 575) else (if x < 351 then 8767 else 567))
        else
          if x < 368 then
            if x < 360 then
              if x < 356 then
                (if x < 354 then (if x < 353 then 393275 else 491579) else (if x < 355 then 393279 else 491583))
              else
                (if x < 358 then (if x < 357 then 393279 else 491583) else (if x < 359 then 262207 else 360511))
            else
              if x < 364 then
                (if x < 362 then (if x < 361 then 393791 else 458815) else (if x < 363 then 262719 else 327743))
              else
                (if x < 366 then (if x < 365 then 401983 else 459327) else (if x < 367 then 270911 else 328255))
          else
            if x < 376 then
              if x < 372 then
                (if x < 370 then (if x < 369 then 393787 else 426043) else (if x < 371 then 393791 else 426047))
              else
                (if x < 374 then (if x < 373 then 393791 else 426047) else (if x < 375 then 262719 else 294975))
            else
              if x < 380 then
                (if x < 378 then (if x < 377 then 394047 else 393279) else (if x < 379 then 262975 else 262207))
              else
                (if x < 382 then (if x < 381 then 402239 else 393791) else (if x < 383 then 271167 else 262719))
    else
      if x < 448 then
        if x < 416 then
          if x < 400 then
            if x < 392 then
              if x < 388 then
                (if x < 386 then (if x < 385 then 56 else 59) else (if x < 387 then 60 else 63))
              else
                (if x < 390 then (if x < 389 then 60 else 63) else (if x < 391 then 1084 else 1087))
            else
              if x < 396 then
                (if x < 394 then (if x < 393 then 8252 else 8255) else (if x < 395 then 9276 else 9279))
              else
                (if x < 398 then (if x < 397 then 9276 else 9279) else (if x < 399 then 11324 else 9278))
          else
            if x < 408 then
              if x < 404 then
                (if x < 402 then (if x < 401 then 58 else 43) else (if x < 403 then 62 else 47))
              else
                (if x < 406 then (if x < 405 then 62 else 47) else (if x < 407 then 1086 else 1071))
            else
              if x < 412 then
                (if x < 410 then (if x < 409 then 8254 else 63) else (if x < 411 then 9278 else 8255))
              else
                (if x < 414 then (if x < 413 then 9278 else 1087) else (if x < 415 then 11326 else 9279))
        else
          if x < 432 then
            if x < 424 then
              if x < 420 then
                (if x < 418 then (if x < 417 then 59 else 49211) else (if x < 419 then 63 else 49215))
              else
                (if x < 422 then (if x < 421 then 63 else 49215) else (if x < 423 then 1087 else 50239))
            else
              if x < 428 then
                (if x < 426 then (if x < 425 then 8255 else 32831) else (if x < 427 then 9279 else 63))
              else
                (if x < 430 then (if x < 429 then 9279 else 63) else (if x < 431 then 11327 else 1087))
          else
            if x < 440 then
              if x < 436 then
                (if x < 434 then (if x < 433 then 43 else 49195) else (if x < 435 then 47 else 49199))
              else
                (if x < 438 then (if x < 437 then 47 else 49199) else (if x < 439 then 1071 else 50223))
            else
              if x < 444 then
                (if x < 442 then (if x < 441 then 63 else 32815) else (if x < 443 then 8255 else 47))
              else
                (if x < 446 then (if x < 445 then 8255 else 47) else (if x < 447 then 9279 else 1071))
      else
        if x < 480 then
          if x < 464 then
            if x < 456 then
              if x < 452 then
                (if x < 450 then (if x < 449 then 32827 else 114747) else (if x < 451 then 32831 else 114751))
              else
                (if x < 454 then (if x < 453 then 32831 else 114751) else (if x < 455 then 63 else 98367))
            else
              if x < 460 then
                (if x < 458 then (if x < 457 then 63 else 98367) else (if x < 459 then 8255 else 65599))
              else
                (if x < 462 then (if x < 461 then 8255 else 65599) else (if x < 463 then 10303 else 63))
          else
            if x < 472 then
              if x < 468 then
                (if x < 466 then (if x < 465 then 59 else 49211) else (if x < 467 then 63 else 49215))
              else
                (if x < 470 then (if x < 469 then 63 else 49215) else (if x < 471 then 575 else 32831))
            else
              if x < 476 then
                (if x < 474 then (if x < 473 then 575 else 32831) else (if x < 475 then 63 else 63))
              else
                (if x < 478 then (if x < 477 then 8767 else 63) else (if x < 479 then 8255 else 575))
        else
          if x < 496 then
            if x < 488 then
              if x < 484 then
                (if x < 482 then (if x < 481 then 426043 else 507963) else (if x < 483 then 426047 else 507967))
              else
                (if x < 486 then (if x < 485 then 426047 else 507967) else (if x < 487 then 294975 else 376895))
            else
              if x < 492 then
                (if x < 490 then (if x < 489 then 393279 else 491583) else (if x < 491 then 262207 else 458815))
              else
                (if x < 494 then (if x < 493 then 401471 else 458815) else (if x < 495 then 270399 else 327743))
          else
            if x < 504 then
              if x < 500 then
                (if x < 498 then (if x < 497 then 393275 else 442427) else (if x < 499 then 393279 else 442431))
              else
                (if x < 502 then (if x < 501 then 393279 else 442431) else (if x < 503 then 262207 else 311359))
            else
              if x < 508 then
                (if x < 506 then (if x < 505 then 393791 else 426047) else (if x < 507 then 262719 else 393279))
              else
                (if x < 510 then (if x < 509 then 401983 else 393279) else (if x < 511 then 270911 else 262207))

/-- Dispatch `capVal s x` for `s ∈ Fin 5` and `x ∈ [0, 512)`. -/
def capVal (s : Nat) (x : Nat) : Nat :=
  match s with
  | 0 => capValS0 x
  | 1 => capValS1 x
  | 2 => capValS2 x
  | 3 => capValS3 x
  | _ => capValS4 x

/-- Per-vertex range and edge contraction check for `capF6` at input `x < 512`. -/
def checkCapS (s x : Nat) : Bool :=
  let v := capVal s x
  decide (v < 1048576) &&
  (if x.testBit 8 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 256)) ≤ 2)) &&
  (if x.testBit 7 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 128)) ≤ 1)) &&
  (if x.testBit 6 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 64)) ≤ 3)) &&
  (if x.testBit 5 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 32)) ≤ 2)) &&
  (if x.testBit 4 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 16)) ≤ 1)) &&
  (if x.testBit 3 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 8)) ≤ 2)) &&
  (if x.testBit 2 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 4)) ≤ 1)) &&
  (if x.testBit 1 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 2)) ≤ 1)) &&
  (if x.testBit 0 then true else decide (popcountLow 20 (v ^^^ capVal s (x + 1)) ≤ 2))

def checkCapK23 (x : Nat) : Bool :=
  let v0 := capValS0 x
  let v1 := capValS1 x
  let v2 := capValS2 x
  let v3 := capValS3 x
  let v4 := capValS4 x
  decide (popcountLow 20 (v0 ^^^ v1) ≤ 1) &&
  decide (popcountLow 20 (v0 ^^^ v2) ≤ 1) &&
  decide (popcountLow 20 (v0 ^^^ v3) ≤ 1) &&
  decide (popcountLow 20 (v4 ^^^ v1) ≤ 1) &&
  decide (popcountLow 20 (v4 ^^^ v2) ≤ 1) &&
  decide (popcountLow 20 (v4 ^^^ v3) ≤ 1)

def checkCapVertex (x : Nat) : Bool :=
  checkCapK23 x &&
  checkCapS 0 x && checkCapS 1 x && checkCapS 2 x && checkCapS 3 x && checkCapS 4 x

private theorem cap_check_blk0 : checkRange checkCapVertex 7 0 = true := rfl
private theorem cap_check_blk1 : checkRange checkCapVertex 7 128 = true := rfl
private theorem cap_check_blk2 : checkRange checkCapVertex 7 256 = true := rfl
private theorem cap_check_blk3 : checkRange checkCapVertex 7 384 = true := rfl

private theorem capVal_lt (s : Fin 5) (x : Fin 512) : capVal s.val x.val < 2 ^ 20 := by
  have cap_checkS_all (s : Fin 5) (x : Fin 512) : checkCapS s.val x.val = true := by
    have cap_check_all (x : Nat) (hx : x < 512) : checkCapVertex x = true := by
      by_cases h0 : x < 128
      · exact checkRange_sound checkCapVertex 7 0 cap_check_blk0 x (Nat.zero_le x) h0
      by_cases h1 : x < 256
      · exact checkRange_sound checkCapVertex 7 128 cap_check_blk1 x (Nat.le_of_not_lt h0) h1
      by_cases h2 : x < 384
      · exact checkRange_sound checkCapVertex 7 256 cap_check_blk2 x (Nat.le_of_not_lt h1) h2
      exact checkRange_sound checkCapVertex 7 384 cap_check_blk3 x (Nat.le_of_not_lt h2) hx
    have h := cap_check_all x.val x.isLt
    unfold checkCapVertex at h
    simp only [Bool.and_eq_true] at h
    rcases s with ⟨sv, hsv⟩
    match sv, hsv with
    | 0, _ => exact h.1.1.1.1.2
    | 1, _ => exact h.1.1.1.2
    | 2, _ => exact h.1.1.2
    | 3, _ => exact h.1.2
    | 4, _ => exact h.2
    | sv + 5, h => exact absurd (Nat.le_add_left 5 sv) (Nat.not_le_of_gt h)
  have h := cap_checkS_all s x
  unfold checkCapS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1

/-- Weighted `K_{2,3}` terminal cap for `F6` mapping a state and nine input bits to 20 output bits. -/
def capF6 (s : Fin 5) (x : Fin 512) : Fin (2 ^ 20) :=
  ⟨capVal s.val x.val, capVal_lt s x⟩

/-- `capF6` satisfies the weighted `K_{2,3}` contraction condition on all pairs. -/
theorem capF6_contraction (s1 s2 : Fin 5) (x1 x2 : Fin 512) :
    hammingDistNat 20 (capF6 s1 x1).val (capF6 s2 x2).val ≤
      phiK23 s1 s2 + weightedHammingDistNat 9 capAlpha x1.val x2.val := by
  have capF6_undirected_cube_edge (s : Fin 5) :
      ∀ (x : Fin (2 ^ 9)) (i : Fin 9),
        bitAt 9 x.val i = false →
        hammingDistNat 20 (capF6 s x).val (capF6 s (flipBit 9 x i)).val ≤ capAlpha i := by
    have cap_checkS_all (s : Fin 5) (x : Fin 512) : checkCapS s.val x.val = true := by
      have cap_check_all (x : Nat) (hx : x < 512) : checkCapVertex x = true := by
        by_cases h0 : x < 128
        · exact checkRange_sound checkCapVertex 7 0 cap_check_blk0 x (Nat.zero_le x) h0
        by_cases h1 : x < 256
        · exact checkRange_sound checkCapVertex 7 128 cap_check_blk1 x (Nat.le_of_not_lt h0) h1
        by_cases h2 : x < 384
        · exact checkRange_sound checkCapVertex 7 256 cap_check_blk2 x (Nat.le_of_not_lt h1) h2
        exact checkRange_sound checkCapVertex 7 384 cap_check_blk3 x (Nat.le_of_not_lt h2) hx
      have h := cap_check_all x.val x.isLt
      unfold checkCapVertex at h
      simp only [Bool.and_eq_true] at h
      rcases s with ⟨sv, hsv⟩
      match sv, hsv with
      | 0, _ => exact h.1.1.1.1.2
      | 1, _ => exact h.1.1.1.2
      | 2, _ => exact h.1.1.2
      | 3, _ => exact h.1.2
      | 4, _ => exact h.2
      | sv + 5, h => exact absurd (Nat.le_add_left 5 sv) (Nat.not_le_of_gt h)
    intro x i hfalse
    have hflip := flipBit_val_of_false x i hfalse
    change hammingDistNat 20 (capVal s.val x.val) (capVal s.val (flipBit 9 x i).val) ≤ capAlpha i
    rw [hflip, hammingDistNat_eq_popcountLow_xor]
    have hchk := cap_checkS_all s x
    unfold checkCapS at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      have hk := hchk.1.1.1.1.1.1.1.1.2
      have htb : x.val.testBit 8 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 1, _ =>
      have hk := hchk.1.1.1.1.1.1.1.2
      have htb : x.val.testBit 7 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 2, _ =>
      have hk := hchk.1.1.1.1.1.1.2
      have htb : x.val.testBit 6 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 3, _ =>
      have hk := hchk.1.1.1.1.1.2
      have htb : x.val.testBit 5 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 4, _ =>
      have hk := hchk.1.1.1.1.2
      have htb : x.val.testBit 4 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 5, _ =>
      have hk := hchk.1.1.1.2
      have htb : x.val.testBit 3 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 6, _ =>
      have hk := hchk.1.1.2
      have htb : x.val.testBit 2 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 7, _ =>
      have hk := hchk.1.2
      have htb : x.val.testBit 1 = false := hfalse
      simpa [htb, capAlpha] using hk
    | 8, _ =>
      have hk := hchk.2
      have htb : x.val.testBit 0 = false := hfalse
      simpa [htb, capAlpha] using hk
    | iv + 9, h => omega
  have capF6_state_contraction (s1 s2 : Fin 5) (x : Fin 512) :
      hammingDistNat 20 (capF6 s1 x).val (capF6 s2 x).val ≤ phiK23 s1 s2 := by
    have cap_check_all (x : Nat) (hx : x < 512) : checkCapVertex x = true := by
      by_cases h0 : x < 128
      · exact checkRange_sound checkCapVertex 7 0 cap_check_blk0 x (Nat.zero_le x) h0
      by_cases h1 : x < 256
      · exact checkRange_sound checkCapVertex 7 128 cap_check_blk1 x (Nat.le_of_not_lt h0) h1
      by_cases h2 : x < 384
      · exact checkRange_sound checkCapVertex 7 256 cap_check_blk2 x (Nat.le_of_not_lt h1) h2
      exact checkRange_sound checkCapVertex 7 384 cap_check_blk3 x (Nat.le_of_not_lt h2) hx
    have h := cap_check_all x.val x.isLt
    unfold checkCapVertex checkCapK23 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h01 : hammingDistNat 20 (capValS0 x.val) (capValS1 x.val) ≤ 1 := by
      rw [hammingDistNat_eq_popcountLow_xor]; exact h.1.1.1.1.1.1.1.1.1.1
    have h02 : hammingDistNat 20 (capValS0 x.val) (capValS2 x.val) ≤ 1 := by
      rw [hammingDistNat_eq_popcountLow_xor]; exact h.1.1.1.1.1.1.1.1.1.2
    have h03 : hammingDistNat 20 (capValS0 x.val) (capValS3 x.val) ≤ 1 := by
      rw [hammingDistNat_eq_popcountLow_xor]; exact h.1.1.1.1.1.1.1.1.2
    have h41 : hammingDistNat 20 (capValS4 x.val) (capValS1 x.val) ≤ 1 := by
      rw [hammingDistNat_eq_popcountLow_xor]; exact h.1.1.1.1.1.1.1.2
    have h42 : hammingDistNat 20 (capValS4 x.val) (capValS2 x.val) ≤ 1 := by
      rw [hammingDistNat_eq_popcountLow_xor]; exact h.1.1.1.1.1.1.2
    have h43 : hammingDistNat 20 (capValS4 x.val) (capValS3 x.val) ≤ 1 := by
      rw [hammingDistNat_eq_popcountLow_xor]; exact h.1.1.1.1.1.2
    have h10 : hammingDistNat 20 (capValS1 x.val) (capValS0 x.val) ≤ 1 := by rw [hammingDistNat_symm]; exact h01
    have h20 : hammingDistNat 20 (capValS2 x.val) (capValS0 x.val) ≤ 1 := by rw [hammingDistNat_symm]; exact h02
    have h30 : hammingDistNat 20 (capValS3 x.val) (capValS0 x.val) ≤ 1 := by rw [hammingDistNat_symm]; exact h03
    have h14 : hammingDistNat 20 (capValS1 x.val) (capValS4 x.val) ≤ 1 := by rw [hammingDistNat_symm]; exact h41
    have h24 : hammingDistNat 20 (capValS2 x.val) (capValS4 x.val) ≤ 1 := by rw [hammingDistNat_symm]; exact h42
    have h34 : hammingDistNat 20 (capValS3 x.val) (capValS4 x.val) ≤ 1 := by rw [hammingDistNat_symm]; exact h43
    rcases s1 with ⟨a, ha⟩; rcases s2 with ⟨b, hb⟩
    match a, ha, b, hb with
    | 0, _, 0, _ => simp [capF6, capVal, phiK23, hammingDistNat_self]
    | 1, _, 1, _ => simp [capF6, capVal, phiK23, hammingDistNat_self]
    | 2, _, 2, _ => simp [capF6, capVal, phiK23, hammingDistNat_self]
    | 3, _, 3, _ => simp [capF6, capVal, phiK23, hammingDistNat_self]
    | 4, _, 4, _ => simp [capF6, capVal, phiK23, hammingDistNat_self]
    | 0, _, 1, _ => simpa [capF6, capVal, phiK23] using h01
    | 0, _, 2, _ => simpa [capF6, capVal, phiK23] using h02
    | 0, _, 3, _ => simpa [capF6, capVal, phiK23] using h03
    | 4, _, 1, _ => simpa [capF6, capVal, phiK23] using h41
    | 4, _, 2, _ => simpa [capF6, capVal, phiK23] using h42
    | 4, _, 3, _ => simpa [capF6, capVal, phiK23] using h43
    | 1, _, 0, _ => simpa [capF6, capVal, phiK23] using h10
    | 2, _, 0, _ => simpa [capF6, capVal, phiK23] using h20
    | 3, _, 0, _ => simpa [capF6, capVal, phiK23] using h30
    | 1, _, 4, _ => simpa [capF6, capVal, phiK23] using h14
    | 2, _, 4, _ => simpa [capF6, capVal, phiK23] using h24
    | 3, _, 4, _ => simpa [capF6, capVal, phiK23] using h34
    | 0, _, 4, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS0 x.val) (capValS1 x.val) (capValS4 x.val)) (Nat.add_le_add h01 h14)
    | 4, _, 0, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS4 x.val) (capValS1 x.val) (capValS0 x.val)) (Nat.add_le_add h41 h10)
    | 1, _, 2, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS1 x.val) (capValS0 x.val) (capValS2 x.val)) (Nat.add_le_add h10 h02)
    | 2, _, 1, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS2 x.val) (capValS0 x.val) (capValS1 x.val)) (Nat.add_le_add h20 h01)
    | 1, _, 3, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS1 x.val) (capValS0 x.val) (capValS3 x.val)) (Nat.add_le_add h10 h03)
    | 3, _, 1, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS3 x.val) (capValS0 x.val) (capValS1 x.val)) (Nat.add_le_add h30 h01)
    | 2, _, 3, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS2 x.val) (capValS0 x.val) (capValS3 x.val)) (Nat.add_le_add h20 h03)
    | 3, _, 2, _ =>
      exact Nat.le_trans (hammingDistNat_triangle 20 (capValS3 x.val) (capValS0 x.val) (capValS2 x.val)) (Nat.add_le_add h30 h02)
    | a + 5, ha, _, _ => exact absurd (Nat.le_add_left 5 a) (Nat.not_le_of_gt ha)
    | _, _, b + 5, hb => exact absurd (Nat.le_add_left 5 b) (Nat.not_le_of_gt hb)
  have hS := capF6_state_contraction s1 s2 x1
  have hQ : hammingDistNat 20 (capF6 s2 x1).val (capF6 s2 x2).val ≤
      weightedHammingDistNat 9 capAlpha x1.val x2.val :=
    @weighted_edge_contraction_implies_all_pairs 9 20 capAlpha (capF6 s2)
      (@directed_of_undirected_weighted_edge 9 20 capAlpha (capF6 s2) (capF6_undirected_cube_edge s2))
      x1 x2
  have htri := hammingDistNat_triangle 20 (capF6 s1 x1).val (capF6 s2 x1).val (capF6 s2 x2).val
  omega

/-! ## 4. General `m`-step transducer and contraction proof -/

structure TransducerInput (m : Nat) where
  initBits : Fin 8
  stepBits : Fin m → Fin 4
  capBits  : Fin 512

structure TransducerOutput (m : Nat) where
  initBit  : Bool
  stepBits : Fin m → Fin 4
  capBits  : Fin (2 ^ 20)

def inputDist (m : Nat) (x1 x2 : TransducerInput m) : Nat :=
  hammingDistNat 3 x1.initBits.val x2.initBits.val +
  sumFin m (fun t => hammingDistNat 2 (x1.stepBits t).val (x2.stepBits t).val) +
  weightedHammingDistNat 9 capAlpha x1.capBits.val x2.capBits.val

def outputDist (m : Nat) (y1 y2 : TransducerOutput m) : Nat :=
  boolDist y1.initBit y2.initBit +
  sumFin m (fun t => hammingDistNat 2 (y1.stepBits t).val (y2.stepBits t).val) +
  hammingDistNat 20 y1.capBits.val y2.capBits.val

/-- Core-Lean-4 `finSnoc` appending an element at `Fin.last m`. -/
def finSnoc {α : Type} {m : Nat} (f : Fin m → α) (x : α) (t : Fin (m + 1)) : α :=
  if h : t.val < m then f ⟨t.val, h⟩ else x

private theorem finSnoc_castSucc {α : Type} {m : Nat} (f : Fin m → α) (x : α) (i : Fin m) :
    finSnoc f x i.castSucc = f i := by
  unfold finSnoc
  simp [Fin.castSucc, i.isLt]

private theorem finSnoc_last {α : Type} {m : Nat} (f : Fin m → α) (x : α) :
    finSnoc f x (Fin.last m) = x := by
  unfold finSnoc
  simp [Fin.last]

/-- Runs `m` iterations of `stepK23` starting from state `s0`. -/
def runSteps : (m : Nat) → Fin 5 → (Fin m → Fin 4) → Fin 5 × (Fin m → Fin 4)
  | 0, s0, _ => (s0, Fin.elim0)
  | m + 1, s0, us =>
    let prev := runSteps m s0 (fun t => us t.castSucc)
    let nxt := stepK23 prev.1 (us (Fin.last m))
    (nxt.1, finSnoc prev.2 nxt.2)

/-- Iterating `stepK23` for `m` steps preserves the `K_{2,3}` state contraction bound. -/
theorem runSteps_contraction :
    ∀ (m : Nat) (s1 s2 : Fin 5) (u1 u2 : Fin m → Fin 4),
      phiK23 (runSteps m s1 u1).1 (runSteps m s2 u2).1 +
        sumFin m (fun t => hammingDistNat 2 ((runSteps m s1 u1).2 t).val ((runSteps m s2 u2).2 t).val) ≤
      phiK23 s1 s2 + sumFin m (fun t => hammingDistNat 2 (u1 t).val (u2 t).val)
  | 0, s1, s2, _, _ => by
    simp [runSteps, sumFin]
  | m + 1, s1, s2, u1, u2 => by
    have ih := runSteps_contraction m s1 s2 (fun t => u1 t.castSucc) (fun t => u2 t.castSucc)
    let r1 := runSteps m s1 (fun t => u1 t.castSucc)
    let r2 := runSteps m s2 (fun t => u2 t.castSucc)
    have hstep := stepK23_contraction r1.1 r2.1 (u1 (Fin.last m)) (u2 (Fin.last m))
    simp only [runSteps, sumFin]
    have hsnoc : sumFin m (fun i => hammingDistNat 2
          (finSnoc r1.2 (stepK23 r1.1 (u1 (Fin.last m))).2 i.castSucc).val
          (finSnoc r2.2 (stepK23 r2.1 (u2 (Fin.last m))).2 i.castSucc).val) =
        sumFin m (fun i => hammingDistNat 2 (r1.2 i).val (r2.2 i).val) := by
      apply sumFin_congr
      intro i
      rw [finSnoc_castSucc, finSnoc_castSucc]
    change phiK23 (stepK23 r1.1 (u1 (Fin.last m))).1 (stepK23 r2.1 (u2 (Fin.last m))).1 +
      (sumFin m (fun i => hammingDistNat 2
          (finSnoc r1.2 (stepK23 r1.1 (u1 (Fin.last m))).2 i.castSucc).val
          (finSnoc r2.2 (stepK23 r2.1 (u2 (Fin.last m))).2 i.castSucc).val) +
       hammingDistNat 2
          (finSnoc r1.2 (stepK23 r1.1 (u1 (Fin.last m))).2 (Fin.last m)).val
          (finSnoc r2.2 (stepK23 r2.1 (u2 (Fin.last m))).2 (Fin.last m)).val) ≤
      phiK23 s1 s2 +
        (sumFin m (fun i => hammingDistNat 2 (u1 i.castSucc).val (u2 i.castSucc).val) +
         hammingDistNat 2 (u1 (Fin.last m)).val (u2 (Fin.last m)).val)
    rw [hsnoc, finSnoc_last, finSnoc_last]
    dsimp only [r1, r2] at hstep ⊢
    omega

/-- Flattened `m`-step `K_{2,3}` transducer map. -/
def runTransducer (m : Nat) (x : TransducerInput m) : TransducerOutput m :=
  let initRes := initK23 x.initBits
  let stepRes := runSteps m initRes.1 x.stepBits
  let capRes  := capF6 stepRes.1 x.capBits
  ⟨initRes.2, stepRes.2, capRes⟩

/-- `runTransducer m` is a weighted contraction for every `m : Nat`. -/
theorem runTransducer_contraction (m : Nat) (x1 x2 : TransducerInput m) :
    outputDist m (runTransducer m x1) (runTransducer m x2) ≤ inputDist m x1 x2 := by
  unfold outputDist inputDist runTransducer
  dsimp only
  have h1 := initK23_contraction x1.initBits x2.initBits
  have h2 := runSteps_contraction m (initK23 x1.initBits).1 (initK23 x2.initBits).1 x1.stepBits x2.stepBits
  have h3 := capF6_contraction
    (runSteps m (initK23 x1.initBits).1 x1.stepBits).1
    (runSteps m (initK23 x2.initBits).1 x2.stepBits).1
    x1.capBits x2.capBits
  omega

/-! ## 5. Party schedules for `F_{6+k}` -/

/-- Number of transducer steps for parameter `k : Nat`: `m = (k + 1) / 2`. -/
def familySteps (k : Nat) : Nat := (k + 1) / 2

/-- Maps each party `p : Fin (6 + k + 1)` to its base representative in `Fin 7` for the `F6` cap
    (`0..5` stay fixed, `a`-ladder maps to `1`, `b`-ladder maps to `2`, purifier `6 + k` maps to `6`). -/
def partyBaseRep (k : Nat) (p : Fin (6 + k + 1)) : Fin 7 :=
  if h0 : p.val < 6 then ⟨p.val, by omega⟩
  else if hO : p.val = 6 + k then ⟨6, by decide⟩
  else if (p.val - 6) % 2 = 0 then ⟨1, by decide⟩
  else ⟨2, by decide⟩

/-- Base cap LHS occurrence bitstring (width 9) for base party `q : Fin 7`. -/
def baseCapOccL (q : Fin 7) : Fin 512 :=
  match q.val with
  | 0 => ⟨481, by decide⟩ -- p=1: 111100001
  | 1 => ⟨17, by decide⟩  -- p=2: 000010001
  | 2 => ⟨398, by decide⟩ -- p=3: 110001110
  | 3 => ⟨380, by decide⟩ -- p=4: 101111100
  | 4 => ⟨75, by decide⟩  -- p=5: 001001011
  | 5 => ⟨183, by decide⟩ -- p=6: 010110111
  | _ => ⟨0, by decide⟩   -- O:   000000000

/-- Base cap RHS occurrence bitstring (width 20) for base party `q : Fin 7`. -/
def baseCapOccR (q : Fin 7) : Fin (2 ^ 20) :=
  match q.val with
  | 0 => ⟨507963, by decide⟩ -- p=1
  | 1 => ⟨524355, by decide⟩ -- p=2
  | 2 => ⟨15420, by decide⟩  -- p=3
  | 3 => ⟨406463, by decide⟩ -- p=4
  | 4 => ⟨68471, by decide⟩  -- p=5
  | 5 => ⟨50383, by decide⟩  -- p=6
  | _ => ⟨0, by decide⟩      -- O

/-- Target `K_{2,3}` state entering `capF6` for base party `q : Fin 7`. -/
def baseCapState (q : Fin 7) : Fin 5 :=
  match q.val with
  | 0 => ⟨4, by decide⟩ -- p=1
  | 1 => ⟨1, by decide⟩ -- p=2 (A)
  | 2 => ⟨2, by decide⟩ -- p=3 (B)
  | 3 => ⟨0, by decide⟩ -- p=4 (Z)
  | 4 => ⟨0, by decide⟩ -- p=5 (Z)
  | 5 => ⟨3, by decide⟩ -- p=6 (C)
  | _ => ⟨4, by decide⟩ -- O

/-- Boundary conditions of `capF6` on the seven base representatives. -/
theorem capF6_base_boundary :
    ∀ q : Fin 7, capF6 (baseCapState q) (baseCapOccL q) = baseCapOccR q := by
  intro q
  apply Fin.ext
  rcases q with ⟨qv, hqv⟩
  match qv, hqv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | qv + 7, h => omega

/-- Left-hand occurrence word for party `p : Fin (6 + k + 1)` in `F_{6+k}`. -/
def familyOccL (k : Nat) (p : Fin (6 + k + 1)) : TransducerInput (familySteps k) :=
  let m := familySteps k
  let initBits : Fin 8 :=
    if p.val = 3 || p.val = 4 then ⟨7, by decide⟩
    else if p.val = 1 then ⟨4, by decide⟩
    else if p.val = 2 then ⟨2, by decide⟩
    else if p.val = 5 then ⟨1, by decide⟩
    else if p.val ≥ 6 && p.val < 6 + k && (p.val - 6) % 2 = 0 then ⟨7, by decide⟩
    else ⟨0, by decide⟩
  let stepBits : Fin m → Fin 4 := fun t =>
    if p.val = 3 || p.val = 4 then ⟨3, by decide⟩
    else if p.val = 2 then ⟨3, by decide⟩
    else if p.val = 5 then ⟨1, by decide⟩
    else if p.val = 0 || p.val = 1 || p.val = 6 + k then ⟨0, by decide⟩
    else if (p.val - 6) % 2 = 0 then
      if t.val < (p.val - 6) / 2 then ⟨3, by decide⟩ else ⟨0, by decide⟩
    else
      if t.val < (p.val - 7) / 2 then ⟨0, by decide⟩
      else if t.val = (p.val - 7) / 2 then ⟨2, by decide⟩
      else ⟨3, by decide⟩
  ⟨initBits, stepBits, baseCapOccL (partyBaseRep k p)⟩

/-- Right-hand occurrence word for party `p : Fin (6 + k + 1)` in `F_{6+k}`. -/
def familyOccR (k : Nat) (p : Fin (6 + k + 1)) : TransducerOutput (familySteps k) :=
  let m := familySteps k
  let initBit : Bool :=
    p.val = 3 || p.val = 4 || (p.val ≥ 6 && p.val < 6 + k && (p.val - 6) % 2 = 0)
  let stepBits : Fin m → Fin 4 := fun t =>
    if p.val = 3 || p.val = 4 then ⟨3, by decide⟩
    else if p.val = 2 then ⟨3, by decide⟩
    else if p.val = 5 then ⟨1, by decide⟩
    else if p.val = 0 || p.val = 1 || p.val = 6 + k then ⟨0, by decide⟩
    else if (p.val - 6) % 2 = 0 then
      if t.val < (p.val - 6) / 2 then ⟨3, by decide⟩
      else if t.val = (p.val - 6) / 2 then ⟨1, by decide⟩
      else ⟨0, by decide⟩
    else
      if t.val ≤ (p.val - 7) / 2 then ⟨0, by decide⟩
      else ⟨3, by decide⟩
  ⟨initBit, stepBits, baseCapOccR (partyBaseRep k p)⟩

/-! ## 6. Boundary conditions for all `k` -/

/-- Constant-state lemma for `runSteps`: if `(s, u)` is a fixed point of `stepK23` with output `y`,
    running `m` constant steps keeps state `s` and emits `y` at every step. -/
private theorem runSteps_const (s : Fin 5) (u y : Fin 4) (hfix : stepK23 s u = (s, y)) :
    ∀ (m : Nat), runSteps m s (fun _ => u) = (s, fun _ => y)
  | 0 => by
    simp only [runSteps]
    congr 1
    funext t
    exact Fin.elim0 t
  | m + 1 => by
    simp only [runSteps, runSteps_const s u y hfix m, hfix]
    congr 1
    funext t
    refine Fin.lastCases ?_ ?_ t
    · exact finSnoc_last _ _
    · intro i; exact finSnoc_castSucc _ _ i

/-- Transition-at-index-`i` lemma for `a_i` parties (`0 -> 1` at step `i`, `11 -> 11` before, `00 -> 00` after). -/
private theorem runSteps_a_party (i : Nat) :
    ∀ (m : Nat),
      runSteps m ⟨0, by decide⟩
        (fun t => if t.val < i then ⟨3, by decide⟩ else ⟨0, by decide⟩) =
      (if i < m then ⟨1, by decide⟩ else ⟨0, by decide⟩,
       fun t => if t.val < i then ⟨3, by decide⟩ else if t.val = i then ⟨1, by decide⟩ else ⟨0, by decide⟩)
  | 0 => by
    simp only [runSteps]
    have h0 : ¬ (i < 0) := Nat.not_lt_zero i
    simp only [h0, ↓reduceIte]
    congr 1; funext t; exact Fin.elim0 t
  | m + 1 => by
    have ih := runSteps_a_party i m
    have hfun : (fun t : Fin m => if t.castSucc.val < i then (⟨3, by decide⟩ : Fin 4) else ⟨0, by decide⟩) =
        (fun t : Fin m => if t.val < i then ⟨3, by decide⟩ else ⟨0, by decide⟩) := rfl
    simp only [runSteps, hfun, ih]
    by_cases hlt : m < i
    · have h1 : ¬ (i < m) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
      have h2 : ¬ (i < m + 1) := Nat.not_lt_of_ge hlt
      have hlast : (Fin.last m).val < i := by simpa [Fin.last] using hlt
      simp only [h1, h2, hlast, ↓reduceIte]
      have hs : stepK23 ⟨0, by decide⟩ ⟨3, by decide⟩ = (⟨0, by decide⟩, ⟨3, by decide⟩) := rfl
      rw [hs]
      congr 1
      funext t
      refine Fin.lastCases ?_ ?_ t
      · rw [finSnoc_last]; simp [Fin.last, hlt]
      · intro j; rw [finSnoc_castSucc]; rfl
    · by_cases heq : m = i
      · subst heq
        have h1 : ¬ (m < m) := Nat.lt_irrefl m
        have h2 : m < m + 1 := Nat.lt_succ_self m
        have hlast_lt : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
        simp only [h1, h2, hlast_lt, ↓reduceIte]
        have hs : stepK23 ⟨0, by decide⟩ ⟨0, by decide⟩ = (⟨1, by decide⟩, ⟨1, by decide⟩) := rfl
        rw [hs]
        congr 1
        funext t
        refine Fin.lastCases ?_ ?_ t
        · rw [finSnoc_last]; simp [Fin.last]
        · intro j; rw [finSnoc_castSucc]; rfl
      · have h1 : i < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have h2 : i < m + 1 := Nat.lt_succ_of_lt h1
        have hlast_lt : ¬ ((Fin.last m).val < i) := by simp [Fin.last]; exact Nat.le_of_lt h1
        simp only [h1, h2, hlast_lt, ↓reduceIte]
        have hs : stepK23 ⟨1, by decide⟩ ⟨0, by decide⟩ = (⟨1, by decide⟩, ⟨0, by decide⟩) := rfl
        rw [hs]
        congr 1
        funext t
        refine Fin.lastCases ?_ ?_ t
        · rw [finSnoc_last]; simp [Fin.last, hlt, heq]
        · intro j; rw [finSnoc_castSucc]; rfl

/-- Transition-at-index-`i` lemma for `b_i` parties (`4 -> 2` at step `i`, `00 -> 00` before, `11 -> 11` after). -/
private theorem runSteps_b_party (i : Nat) :
    ∀ (m : Nat),
      runSteps m ⟨4, by decide⟩
        (fun t => if t.val < i then ⟨0, by decide⟩ else if t.val = i then ⟨2, by decide⟩ else ⟨3, by decide⟩) =
      (if i < m then ⟨2, by decide⟩ else ⟨4, by decide⟩,
       fun t => if t.val ≤ i then ⟨0, by decide⟩ else ⟨3, by decide⟩)
  | 0 => by
    simp only [runSteps]
    have h0 : ¬ (i < 0) := Nat.not_lt_zero i
    simp only [h0, ↓reduceIte]
    congr 1; funext t; exact Fin.elim0 t
  | m + 1 => by
    have ih := runSteps_b_party i m
    have hfun : (fun t : Fin m => if t.castSucc.val < i then (⟨0, by decide⟩ : Fin 4)
          else if t.castSucc.val = i then ⟨2, by decide⟩ else ⟨3, by decide⟩) =
        (fun t : Fin m => if t.val < i then ⟨0, by decide⟩ else if t.val = i then ⟨2, by decide⟩ else ⟨3, by decide⟩) := rfl
    simp only [runSteps, hfun, ih]
    by_cases hlt : m < i
    · have h1 : ¬ (i < m) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
      have h2 : ¬ (i < m + 1) := Nat.not_lt_of_ge hlt
      have hlast : (Fin.last m).val < i := by simpa [Fin.last] using hlt
      have hle : m ≤ i := Nat.le_of_lt hlt
      simp only [h1, h2, hlast, ↓reduceIte]
      have hs : stepK23 ⟨4, by decide⟩ ⟨0, by decide⟩ = (⟨4, by decide⟩, ⟨0, by decide⟩) := rfl
      rw [hs]
      congr 1
      funext t
      refine Fin.lastCases ?_ ?_ t
      · rw [finSnoc_last]; simp [Fin.last, hle]
      · intro j; rw [finSnoc_castSucc]; rfl
    · by_cases heq : m = i
      · subst heq
        have h1 : ¬ (m < m) := Nat.lt_irrefl m
        have h2 : m < m + 1 := Nat.lt_succ_self m
        have hlast_eq : (Fin.last m).val = m := by simp [Fin.last]
        simp only [h1, h2, hlast_eq, ↓reduceIte]
        have hs : stepK23 ⟨4, by decide⟩ ⟨2, by decide⟩ = (⟨2, by decide⟩, ⟨0, by decide⟩) := rfl
        rw [hs]
        congr 1
        funext t
        refine Fin.lastCases ?_ ?_ t
        · rw [finSnoc_last]; simp [Fin.last]
        · intro j; rw [finSnoc_castSucc]; rfl
      · have h1 : i < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have h2 : i < m + 1 := Nat.lt_succ_of_lt h1
        have hlast_lt : ¬ ((Fin.last m).val < i) := by simp [Fin.last]; exact Nat.le_of_lt h1
        have hlast_eq : ¬ ((Fin.last m).val = i) := by simp [Fin.last]; exact heq
        have hnle : ¬ (m ≤ i) := Nat.not_le_of_gt h1
        simp only [h1, h2, hlast_lt, hlast_eq, ↓reduceIte]
        have hs : stepK23 ⟨2, by decide⟩ ⟨3, by decide⟩ = (⟨2, by decide⟩, ⟨3, by decide⟩) := rfl
        rw [hs]
        congr 1
        funext t
        refine Fin.lastCases ?_ ?_ t
        · rw [finSnoc_last]; simp [Fin.last, hnle]
        · intro j; rw [finSnoc_castSucc]; rfl

/-- For every `k` and every party `p`, `runTransducer (familySteps k)` maps `familyOccL k p` to `familyOccR k p`. -/
theorem family_boundary_conditions (k : Nat) (p : Fin (6 + k + 1)) :
    runTransducer (familySteps k) (familyOccL k p) = familyOccR k p := by
  have runTransducer_eq_of {m : Nat} {x : TransducerInput m} {y : TransducerOutput m}
      {s0 sm : Fin 5}
      (hinit : initK23 x.initBits = (s0, y.initBit))
      (hsteps : runSteps m s0 x.stepBits = (sm, y.stepBits))
      (hcap : capF6 sm x.capBits = y.capBits) :
      runTransducer m x = y := by
    unfold runTransducer
    cases y with
    | mk ib sb cb =>
      dsimp only at hinit hsteps hcap ⊢
      rw [hinit]
      dsimp only
      rw [hsteps]
      dsimp only
      rw [hcap]
  rcases p with ⟨pv, hpv⟩
  by_cases hp0 : pv = 0
  · subst hp0
    have hrep : partyBaseRep k ⟨0, hpv⟩ = ⟨0, by decide⟩ := by unfold partyBaseRep; simp
    refine runTransducer_eq_of (s0 := ⟨4, by decide⟩) (sm := ⟨4, by decide⟩) ?_ ?_ ?_
    · dsimp only [familyOccL, familyOccR]; rfl
    · have hconst := runSteps_const ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ rfl (familySteps k)
      simpa [familyOccL, familyOccR] using hconst
    · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨0, by decide⟩
  by_cases hp1 : pv = 1
  · subst hp1
    have hrep : partyBaseRep k ⟨1, hpv⟩ = ⟨1, by decide⟩ := by unfold partyBaseRep; simp
    refine runTransducer_eq_of (s0 := ⟨1, by decide⟩) (sm := ⟨1, by decide⟩) ?_ ?_ ?_
    · dsimp only [familyOccL, familyOccR]; rfl
    · have hconst := runSteps_const ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ rfl (familySteps k)
      simpa [familyOccL, familyOccR] using hconst
    · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨1, by decide⟩
  by_cases hp2 : pv = 2
  · subst hp2
    have hrep : partyBaseRep k ⟨2, hpv⟩ = ⟨2, by decide⟩ := by unfold partyBaseRep; simp
    refine runTransducer_eq_of (s0 := ⟨2, by decide⟩) (sm := ⟨2, by decide⟩) ?_ ?_ ?_
    · dsimp only [familyOccL, familyOccR]; rfl
    · have hconst := runSteps_const ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ rfl (familySteps k)
      simpa [familyOccL, familyOccR] using hconst
    · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨2, by decide⟩
  by_cases hp3 : pv = 3
  · subst hp3
    have hrep : partyBaseRep k ⟨3, hpv⟩ = ⟨3, by decide⟩ := by unfold partyBaseRep; simp
    refine runTransducer_eq_of (s0 := ⟨0, by decide⟩) (sm := ⟨0, by decide⟩) ?_ ?_ ?_
    · dsimp only [familyOccL, familyOccR]; rfl
    · have hconst := runSteps_const ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ rfl (familySteps k)
      simpa [familyOccL, familyOccR] using hconst
    · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨3, by decide⟩
  by_cases hp4 : pv = 4
  · subst hp4
    have hrep : partyBaseRep k ⟨4, hpv⟩ = ⟨4, by decide⟩ := by unfold partyBaseRep; simp
    refine runTransducer_eq_of (s0 := ⟨0, by decide⟩) (sm := ⟨0, by decide⟩) ?_ ?_ ?_
    · dsimp only [familyOccL, familyOccR]; rfl
    · have hconst := runSteps_const ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ rfl (familySteps k)
      simpa [familyOccL, familyOccR] using hconst
    · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨4, by decide⟩
  by_cases hp5 : pv = 5
  · subst hp5
    have hrep : partyBaseRep k ⟨5, hpv⟩ = ⟨5, by decide⟩ := by unfold partyBaseRep; simp
    refine runTransducer_eq_of (s0 := ⟨3, by decide⟩) (sm := ⟨3, by decide⟩) ?_ ?_ ?_
    · dsimp only [familyOccL, familyOccR]; rfl
    · have hconst := runSteps_const ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ rfl (familySteps k)
      simpa [familyOccL, familyOccR] using hconst
    · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨5, by decide⟩
  by_cases hpO : pv = 6 + k
  · subst hpO
    have hrep : partyBaseRep k ⟨6 + k, hpv⟩ = ⟨6, by decide⟩ := by
      unfold partyBaseRep; simp [(_nat_ge6_props (Nat.le_add_right 6 k)).1]
    rcases _nat_ge6_props (Nat.le_add_right 6 k) with ⟨_, hne0, hne1, hne2, hne3, hne4, hne5⟩
    have hne : ¬ (6 + k < 6 + k) := Nat.lt_irrefl (6 + k)
    refine runTransducer_eq_of (s0 := ⟨4, by decide⟩) (sm := ⟨4, by decide⟩) ?_ ?_ ?_
    · simp [familyOccL, familyOccR, initK23, hne1, hne2, hne3, hne4, hne5, hne]
    · have hconst := runSteps_const ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ rfl (familySteps k)
      simpa [familyOccL, familyOccR, hne0, hne1, hne2, hne3, hne4, hne5] using hconst
    · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨6, by decide⟩
  · have hge6 : 6 ≤ pv := by omega
    have hlt6k : pv < 6 + k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpv) hpO
    rcases _nat_ge6_props hge6 with ⟨hnlt6, hne0, hne1, hne2, hne3, hne4, hne5⟩
    have hneO : ¬ (pv = 6 + k) := hpO
    by_cases hpar : (pv - 6) % 2 = 0
    · have hrep : partyBaseRep k ⟨pv, hpv⟩ = ⟨1, by decide⟩ := by
        unfold partyBaseRep
        simp [(_nat_ge6_props hge6).1, hneO, hpar]
      have hilt : (pv - 6) / 2 < familySteps k := by unfold familySteps; omega
      refine runTransducer_eq_of (s0 := ⟨0, by decide⟩) (sm := ⟨1, by decide⟩) ?_ ?_ ?_
      · simp [familyOccL, familyOccR, initK23, hne1, hne2, hne3, hne4, hne5, hge6, hlt6k, hpar]
      · have hrun := runSteps_a_party ((pv - 6) / 2) (familySteps k)
        simp only [hilt, ↓reduceIte] at hrun
        simpa [familyOccL, familyOccR, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar] using hrun
      · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨1, by decide⟩
    · have hrep : partyBaseRep k ⟨pv, hpv⟩ = ⟨2, by decide⟩ := by
        unfold partyBaseRep
        simp [(_nat_ge6_props hge6).1, hneO, hpar]
      have hilt : (pv - 7) / 2 < familySteps k := by unfold familySteps; omega
      refine runTransducer_eq_of (s0 := ⟨4, by decide⟩) (sm := ⟨2, by decide⟩) ?_ ?_ ?_
      · simp [familyOccL, familyOccR, initK23, hne1, hne2, hne3, hne4, hne5, hge6, hlt6k, hpar]
      · have hrun := runSteps_b_party ((pv - 7) / 2) (familySteps k)
        simp only [hilt, ↓reduceIte] at hrun
        simpa [familyOccL, familyOccR, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar] using hrun
      · dsimp only [familyOccL, familyOccR]; rw [hrep]; exact capF6_base_boundary ⟨2, by decide⟩

/-! ## 7. Graph cut inequality for all `k` -/

/-- Vertex-wise encoded `TransducerInput m` from an arbitrary family of graph cuts. -/
def encodeVertexInput {V m : Nat}
    (initCuts : Fin 3 → Fin V → Bool)
    (stepCuts : Fin m → Fin 2 → Fin V → Bool)
    (capCuts  : Fin 9 → Fin V → Bool)
    (v : Fin V) : TransducerInput m :=
  ⟨encodeBits 3 (fun i => initCuts i v),
   fun t => encodeBits 2 (fun j => stepCuts t j v),
   encodeBits 9 (fun c => capCuts c v)⟩

/-- Induced RHS cuts on `Fin V` defined by applying `runTransducer m` pointwise at every vertex. -/
def inducedInitCut {V m : Nat}
    (initCuts : Fin 3 → Fin V → Bool)
    (stepCuts : Fin m → Fin 2 → Fin V → Bool)
    (capCuts  : Fin 9 → Fin V → Bool) : Fin V → Bool :=
  fun v => (runTransducer m (encodeVertexInput initCuts stepCuts capCuts v)).initBit

def inducedStepCut {V m : Nat}
    (initCuts : Fin 3 → Fin V → Bool)
    (stepCuts : Fin m → Fin 2 → Fin V → Bool)
    (capCuts  : Fin 9 → Fin V → Bool)
    (t : Fin m) (j : Fin 2) : Fin V → Bool :=
  fun v => bitAt 2 ((runTransducer m (encodeVertexInput initCuts stepCuts capCuts v)).stepBits t).val j

def inducedCapCut {V m : Nat}
    (initCuts : Fin 3 → Fin V → Bool)
    (stepCuts : Fin m → Fin 2 → Fin V → Bool)
    (capCuts  : Fin 9 → Fin V → Bool)
    (r : Fin 20) : Fin V → Bool :=
  fun v => bitAt 20 (runTransducer m (encodeVertexInput initCuts stepCuts capCuts v)).capBits.val r

/-- For every `k` and every graph with `Nat` edge weights, any family of cuts homologous to the
    left-hand regions of `F_{6+k}` induces homologous right-hand cuts of no greater total weight. -/
theorem family_cut_inequality (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × Nat))
    (bdy : Fin (6 + k + 1) → Fin V)
    (initCuts : Fin 3 → Fin V → Bool)
    (stepCuts : Fin (familySteps k) → Fin 2 → Fin V → Bool)
    (capCuts  : Fin 9 → Fin V → Bool)
    (hInit : ∀ (p : Fin (6 + k + 1)) (i : Fin 3), initCuts i (bdy p) = bitAt 3 (familyOccL k p).initBits.val i)
    (hStep : ∀ (p : Fin (6 + k + 1)) (t : Fin (familySteps k)) (j : Fin 2),
      stepCuts t j (bdy p) = bitAt 2 ((familyOccL k p).stepBits t).val j)
    (hCap  : ∀ (p : Fin (6 + k + 1)) (c : Fin 9), capCuts c (bdy p) = bitAt 9 (familyOccL k p).capBits.val c) :
    (∀ p : Fin (6 + k + 1),
      inducedInitCut initCuts stepCuts capCuts (bdy p) = (familyOccR k p).initBit ∧
      (∀ (t : Fin (familySteps k)) (j : Fin 2),
        inducedStepCut initCuts stepCuts capCuts t j (bdy p) = bitAt 2 ((familyOccR k p).stepBits t).val j) ∧
      (∀ (r : Fin 20),
        inducedCapCut initCuts stepCuts capCuts r (bdy p) = bitAt 20 (familyOccR k p).capBits.val r)) ∧
    cutWeight edges (inducedInitCut initCuts stepCuts capCuts) +
      sumFin (familySteps k) (fun t => sumFin 2 (fun j => cutWeight edges (inducedStepCut initCuts stepCuts capCuts t j))) +
      sumFin 20 (fun r => cutWeight edges (inducedCapCut initCuts stepCuts capCuts r)) ≤
    sumFin 3 (fun i => cutWeight edges (initCuts i)) +
      sumFin (familySteps k) (fun t => sumFin 2 (fun j => cutWeight edges (stepCuts t j))) +
      sumFin 9 (fun c => capAlpha c * cutWeight edges (capCuts c)) := by
  have encodeVertexInput_bdy {V : Nat} (k : Nat)
      (bdy : Fin (6 + k + 1) → Fin V)
      (initCuts : Fin 3 → Fin V → Bool)
      (stepCuts : Fin (familySteps k) → Fin 2 → Fin V → Bool)
      (capCuts  : Fin 9 → Fin V → Bool)
      (hInit : ∀ (p : Fin (6 + k + 1)) (i : Fin 3), initCuts i (bdy p) = bitAt 3 (familyOccL k p).initBits.val i)
      (hStep : ∀ (p : Fin (6 + k + 1)) (t : Fin (familySteps k)) (j : Fin 2),
        stepCuts t j (bdy p) = bitAt 2 ((familyOccL k p).stepBits t).val j)
      (hCap  : ∀ (p : Fin (6 + k + 1)) (c : Fin 9), capCuts c (bdy p) = bitAt 9 (familyOccL k p).capBits.val c)
      (p : Fin (6 + k + 1)) :
      encodeVertexInput initCuts stepCuts capCuts (bdy p) = familyOccL k p := by
    unfold encodeVertexInput
    cases hL : familyOccL k p with
    | mk ib sb cb =>
      congr 1
      · apply fin_eq_of_bitAt_eq; intro i
        rw [bitAt_encodeBits, hInit p i, hL]
      · funext t; apply fin_eq_of_bitAt_eq; intro j
        rw [bitAt_encodeBits, hStep p t j, hL]
      · apply fin_eq_of_bitAt_eq; intro c
        rw [bitAt_encodeBits, hCap p c, hL]
  have transducer_cut_inequality {V m : Nat}
      (edges : List (Fin V × Fin V × Nat))
      (initCuts : Fin 3 → Fin V → Bool)
      (stepCuts : Fin m → Fin 2 → Fin V → Bool)
      (capCuts  : Fin 9 → Fin V → Bool) :
      cutWeight edges (inducedInitCut initCuts stepCuts capCuts) +
        sumFin m (fun t => sumFin 2 (fun j => cutWeight edges (inducedStepCut initCuts stepCuts capCuts t j))) +
        sumFin 20 (fun r => cutWeight edges (inducedCapCut initCuts stepCuts capCuts r)) ≤
      sumFin 3 (fun i => cutWeight edges (initCuts i)) +
        sumFin m (fun t => sumFin 2 (fun j => cutWeight edges (stepCuts t j))) +
        sumFin 9 (fun c => capAlpha c * cutWeight edges (capCuts c)) := by
    have sumFin2_cutWeight_eq_edge_sum {V m : Nat}
        (edges : List (Fin V × Fin V × Nat))
        (cuts : Fin m → Fin 2 → Fin V → Bool) :
        sumFin m (fun t => sumFin 2 (fun j => cutWeight edges (cuts t j))) =
          match edges with
          | [] => 0
          | (u, v, w) :: rest =>
            sumFin m (fun t => sumFin 2 (fun j => if cuts t j u != cuts t j v then 1 else 0)) * w +
            sumFin m (fun t => sumFin 2 (fun j => cutWeight rest (cuts t j))) := by
      cases edges with
      | nil =>
        have h0 : sumFin m (fun t => sumFin 2 (fun j => cutWeight ([] : List (Fin V × Fin V × Nat)) (cuts t j))) =
                  sumFin m (fun _ => 0) := by
          apply sumFin_congr; intro t; simp [sumFin, cutWeight]
        rw [h0, sumFin_zero]
      | cons e rest =>
        rcases e with ⟨u, v, w⟩
        have hsplit : sumFin m (fun t => sumFin 2 (fun j => cutWeight ((u, v, w) :: rest) (cuts t j))) =
            sumFin m (fun t =>
              sumFin 2 (fun j => if cuts t j u != cuts t j v then 1 else 0) * w +
              sumFin 2 (fun j => cutWeight rest (cuts t j))) := by
          apply sumFin_congr
          intro t
          rw [sumFin_cutWeight_eq_edge_sum]
        rw [hsplit, sumFin_add, sumFin_mul_right]
    induction edges with
    | nil =>
      rw [sumFin_cutWeight_eq_edge_sum, sumFin2_cutWeight_eq_edge_sum,
          sumFin_cutWeight_eq_edge_sum, sumFin2_cutWeight_eq_edge_sum,
          sumFin_weighted_cutWeight_eq_edge_sum]
      simp [cutWeight]
    | cons e rest ih =>
      rcases e with ⟨u, v, w⟩
      rw [sumFin_cutWeight_eq_edge_sum, sumFin2_cutWeight_eq_edge_sum,
          sumFin_cutWeight_eq_edge_sum, sumFin2_cutWeight_eq_edge_sum,
          sumFin_weighted_cutWeight_eq_edge_sum]
      simp only [cutWeight]
      let xu := encodeVertexInput initCuts stepCuts capCuts u
      let xv := encodeVertexInput initCuts stepCuts capCuts v
      have hL_init : sumFin 3 (fun i => if initCuts i u != initCuts i v then 1 else 0) =
          hammingDistNat 3 xu.initBits.val xv.initBits.val := by
        unfold hammingDistNat; apply sumFin_congr; intro i
        simp only [xu, xv, encodeVertexInput, bitAt_encodeBits]
      have hL_step : sumFin m (fun t => sumFin 2 (fun j => if stepCuts t j u != stepCuts t j v then 1 else 0)) =
          sumFin m (fun t => hammingDistNat 2 (xu.stepBits t).val (xv.stepBits t).val) := by
        apply sumFin_congr; intro t; unfold hammingDistNat; apply sumFin_congr; intro j
        simp only [xu, xv, encodeVertexInput, bitAt_encodeBits]
      have hL_cap : sumFin 9 (fun c => if capCuts c u != capCuts c v then capAlpha c else 0) =
          weightedHammingDistNat 9 capAlpha xu.capBits.val xv.capBits.val := by
        unfold weightedHammingDistNat; apply sumFin_congr; intro c
        simp only [xu, xv, encodeVertexInput, bitAt_encodeBits]
      have hR_init : (if inducedInitCut initCuts stepCuts capCuts u != inducedInitCut initCuts stepCuts capCuts v then w else 0) =
          boolDist (runTransducer m xu).initBit (runTransducer m xv).initBit * w := by
        unfold inducedInitCut boolDist
        cases ((runTransducer m xu).initBit != (runTransducer m xv).initBit) <;> simp
      have hR_step : sumFin m (fun t => sumFin 2 (fun j =>
            if inducedStepCut initCuts stepCuts capCuts t j u != inducedStepCut initCuts stepCuts capCuts t j v then 1 else 0)) =
          sumFin m (fun t => hammingDistNat 2 ((runTransducer m xu).stepBits t).val ((runTransducer m xv).stepBits t).val) := rfl
      have hR_cap : sumFin 20 (fun r =>
            if inducedCapCut initCuts stepCuts capCuts r u != inducedCapCut initCuts stepCuts capCuts r v then 1 else 0) =
          hammingDistNat 20 (runTransducer m xu).capBits.val (runTransducer m xv).capBits.val := rfl
      rw [hL_init, hL_step, hL_cap, hR_init, hR_step, hR_cap]
      have hcontr : outputDist m (runTransducer m xu) (runTransducer m xv) ≤ inputDist m xu xv :=
        runTransducer_contraction m xu xv
      unfold outputDist inputDist at hcontr
      have hmul : (boolDist (runTransducer m xu).initBit (runTransducer m xv).initBit +
          sumFin m (fun t => hammingDistNat 2 ((runTransducer m xu).stepBits t).val ((runTransducer m xv).stepBits t).val) +
          hammingDistNat 20 (runTransducer m xu).capBits.val (runTransducer m xv).capBits.val) * w ≤
        (hammingDistNat 3 xu.initBits.val xv.initBits.val +
          sumFin m (fun t => hammingDistNat 2 (xu.stepBits t).val (xv.stepBits t).val) +
          weightedHammingDistNat 9 capAlpha xu.capBits.val xv.capBits.val) * w :=
        Nat.mul_le_mul_right w hcontr
      simp only [Nat.add_mul] at hmul
      omega
  refine ⟨?_, transducer_cut_inequality edges initCuts stepCuts capCuts⟩
  intro p
  have henc := encodeVertexInput_bdy k bdy initCuts stepCuts capCuts hInit hStep hCap p
  have hrun : runTransducer (familySteps k) (encodeVertexInput initCuts stepCuts capCuts (bdy p)) = familyOccR k p := by
    rw [henc, family_boundary_conditions k p]
  refine ⟨?_, ?_, ?_⟩
  · unfold inducedInitCut; rw [hrun]
  · intro t j; unfold inducedStepCut; rw [hrun]
  · intro r; unfold inducedCapCut; rw [hrun]

/-! ## 8. Party distinctness and superbalance -/

/-- Distinct parties in `Fin (6 + k + 1)` have distinct left-hand occurrence words in `F_{6+k}`. -/
theorem family_parties_distinct (k : Nat) (p q : Fin (6 + k + 1)) (hne : p ≠ q) :
    familyOccL k p ≠ familyOccL k q := by
  have baseCapOccL_inj : ∀ a b : Fin 7, baseCapOccL a = baseCapOccL b → a = b := by
    decide +revert
  intro heq
  have hinit : (familyOccL k p).initBits = (familyOccL k q).initBits := congrArg TransducerInput.initBits heq
  have hstep : (familyOccL k p).stepBits = (familyOccL k q).stepBits := congrArg TransducerInput.stepBits heq
  have hcap  : (familyOccL k p).capBits  = (familyOccL k q).capBits  := congrArg TransducerInput.capBits  heq
  have hrep_eq : partyBaseRep k p = partyBaseRep k q := baseCapOccL_inj _ _ hcap
  rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
  have hpq : pv ≠ qv := fun h => hne (Fin.ext h)
  by_cases h1 : partyBaseRep k ⟨pv, hpv⟩ = ⟨1, by decide⟩
  · have h2 : partyBaseRep k ⟨qv, hqv⟩ = ⟨1, by decide⟩ := hrep_eq.symm.trans h1
    have hmem : ∀ (v : Nat) (hv : v < 6 + k + 1), partyBaseRep k ⟨v, hv⟩ = ⟨1, by decide⟩ →
        v = 1 ∨ (6 ≤ v ∧ v < 6 + k ∧ (v - 6) % 2 = 0) := by
      intro v hv hr
      unfold partyBaseRep at hr
      by_cases hlt6 : v < 6
      · simp [hlt6] at hr; left; exact congrArg Fin.val hr
      · by_cases hO : v = 6 + k
        · subst hO; simp [(_nat_ge6_props (Nat.le_add_right 6 k)).1] at hr
        · by_cases hev : (v - 6) % 2 = 0
          · right; omega
          · simp [hlt6, hO, hev] at hr
    rcases hmem pv hpv h1 with rfl | ⟨hp6, hpk, hpev⟩ <;>
    rcases hmem qv hqv h2 with rfl | ⟨hq6, hqk, hqev⟩
    · exact hpq rfl
    · simp [familyOccL, (_nat_ge6_props hq6).2.2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.2.1,
        (_nat_ge6_props hq6).2.2.1, (_nat_ge6_props hq6).2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.2.2,
        hq6, hqk, hqev] at hinit
    · simp [familyOccL, (_nat_ge6_props hp6).2.2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.1,
        (_nat_ge6_props hp6).2.2.1, (_nat_ge6_props hp6).2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.2,
        hp6, hpk, hpev] at hinit
    · have hij : (pv - 6) / 2 ≠ (qv - 6) / 2 := by omega
      have hEval : ∀ (t : Fin (familySteps k)),
          (if t.val < (pv - 6) / 2 then (⟨3, by decide⟩ : Fin 4) else ⟨0, by decide⟩) =
          (if t.val < (qv - 6) / 2 then ⟨3, by decide⟩ else ⟨0, by decide⟩) := by
        intro t
        have ht := congrFun hstep t
        simpa [familyOccL, (_nat_ge6_props hp6).2.1, (_nat_ge6_props hp6).2.2.1, (_nat_ge6_props hp6).2.2.2.1,
          (_nat_ge6_props hp6).2.2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.2,
          Nat.ne_of_lt hpk, (_nat_ge6_props hq6).2.1, (_nat_ge6_props hq6).2.2.1,
          (_nat_ge6_props hq6).2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.2.1,
          (_nat_ge6_props hq6).2.2.2.2.2.2, Nat.ne_of_lt hqk, hpev, hqev] using ht
      by_cases hlt : (pv - 6) / 2 < (qv - 6) / 2
      · have htm : (pv - 6) / 2 < familySteps k := by unfold familySteps; omega
        have hc := hEval ⟨(pv - 6) / 2, htm⟩
        simp [hlt] at hc
      · have hgt : (qv - 6) / 2 < (pv - 6) / 2 := by omega
        have htm : (qv - 6) / 2 < familySteps k := by unfold familySteps; omega
        have hc := hEval ⟨(qv - 6) / 2, htm⟩
        simp [hgt] at hc
  · by_cases h2 : partyBaseRep k ⟨pv, hpv⟩ = ⟨2, by decide⟩
    · have h2q : partyBaseRep k ⟨qv, hqv⟩ = ⟨2, by decide⟩ := hrep_eq.symm.trans h2
      have hmem : ∀ (v : Nat) (hv : v < 6 + k + 1), partyBaseRep k ⟨v, hv⟩ = ⟨2, by decide⟩ →
          v = 2 ∨ (6 ≤ v ∧ v < 6 + k ∧ (v - 6) % 2 ≠ 0) := by
        intro v hv hr
        unfold partyBaseRep at hr
        by_cases hlt6 : v < 6
        · simp [hlt6] at hr; left; exact congrArg Fin.val hr
        · by_cases hO : v = 6 + k
          · subst hO; simp [(_nat_ge6_props (Nat.le_add_right 6 k)).1] at hr
          · by_cases hev : (v - 6) % 2 = 0
            · simp [hlt6, hO, hev] at hr
            · right; omega
      rcases hmem pv hpv h2 with rfl | ⟨hp6, hpk, hpodd⟩ <;>
      rcases hmem qv hqv h2q with rfl | ⟨hq6, hqk, hqodd⟩
      · exact hpq rfl
      · simp [familyOccL, (_nat_ge6_props hq6).2.2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.2.1,
          (_nat_ge6_props hq6).2.2.1, (_nat_ge6_props hq6).2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.2.2,
          hq6, hqk, hqodd] at hinit
      · simp [familyOccL, (_nat_ge6_props hp6).2.2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.1,
          (_nat_ge6_props hp6).2.2.1, (_nat_ge6_props hp6).2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.2,
          hp6, hpk, hpodd] at hinit
      · have hij : (pv - 7) / 2 ≠ (qv - 7) / 2 := by omega
        have hEval : ∀ (t : Fin (familySteps k)),
            (if t.val < (pv - 7) / 2 then (⟨0, by decide⟩ : Fin 4)
             else if t.val = (pv - 7) / 2 then ⟨2, by decide⟩ else ⟨3, by decide⟩) =
            (if t.val < (qv - 7) / 2 then ⟨0, by decide⟩
             else if t.val = (qv - 7) / 2 then ⟨2, by decide⟩ else ⟨3, by decide⟩) := by
          intro t
          have ht := congrFun hstep t
          simpa [familyOccL, (_nat_ge6_props hp6).2.1, (_nat_ge6_props hp6).2.2.1, (_nat_ge6_props hp6).2.2.2.1,
            (_nat_ge6_props hp6).2.2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.1, (_nat_ge6_props hp6).2.2.2.2.2.2,
            Nat.ne_of_lt hpk, (_nat_ge6_props hq6).2.1, (_nat_ge6_props hq6).2.2.1,
            (_nat_ge6_props hq6).2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.1, (_nat_ge6_props hq6).2.2.2.2.2.1,
            (_nat_ge6_props hq6).2.2.2.2.2.2, Nat.ne_of_lt hqk, hpodd, hqodd] using ht
        by_cases hlt : (pv - 7) / 2 < (qv - 7) / 2
        · have htm : (pv - 7) / 2 < familySteps k := by unfold familySteps; omega
          have hc := hEval ⟨(pv - 7) / 2, htm⟩
          simp [hlt] at hc
        · have hgt : (qv - 7) / 2 < (pv - 7) / 2 := by omega
          have htm : (qv - 7) / 2 < familySteps k := by unfold familySteps; omega
          have hc := hEval ⟨(qv - 7) / 2, htm⟩
          simp [hgt] at hc
    · have huniq : ∀ (v : Nat) (hv : v < 6 + k + 1),
          partyBaseRep k ⟨v, hv⟩ ≠ ⟨1, by decide⟩ →
          partyBaseRep k ⟨v, hv⟩ ≠ ⟨2, by decide⟩ →
          (v < 6 ∧ (partyBaseRep k ⟨v, hv⟩).val = v) ∨ (v = 6 + k ∧ (partyBaseRep k ⟨v, hv⟩).val = 6) := by
        intro v hv hn1 hn2
        unfold partyBaseRep at hn1 hn2 ⊢
        by_cases hlt6 : v < 6
        · left; simp [hlt6]
        · by_cases hO : v = 6 + k
          · right; refine ⟨hO, ?_⟩; subst hO; simp [(_nat_ge6_props (Nat.le_add_right 6 k)).1]; rfl
          · by_cases hev : (v - 6) % 2 = 0
            · exfalso; apply hn1; simp [hlt6, hO, hev]
            · exfalso; apply hn2; simp [hlt6, hO, hev]
      have h2q : partyBaseRep k ⟨qv, hqv⟩ ≠ ⟨1, by decide⟩ := fun h => h1 (hrep_eq.trans h)
      have h2q' : partyBaseRep k ⟨qv, hqv⟩ ≠ ⟨2, by decide⟩ := fun h => h2 (hrep_eq.trans h)
      rcases huniq pv hpv h1 h2 with ⟨hp6, hpr⟩ | ⟨hpO, hpr⟩ <;>
      rcases huniq qv hqv h2q h2q' with ⟨hq6, hqr⟩ | ⟨hqO, hqr⟩
      · have : pv = qv := by have hv := congrArg Fin.val hrep_eq; omega
        exact hpq this
      · have hv := congrArg Fin.val hrep_eq; omega
      · have hv := congrArg Fin.val hrep_eq; omega
      · exact hpq (hpO.trans hqO.symm)

/-- Active-state predicate for `initK23`: the 5 valid party initial bitstrings `{0, 1, 2, 4, 7}`. -/
def isActiveInit (x : Fin 8) : Bool :=
  x.val == 0 || x.val == 1 || x.val == 2 || x.val == 4 || x.val == 7

/-- Active-transition predicate for `stepK23`: the 7 party transitions
    `(0,0), (0,3), (1,0), (2,3), (3,1), (4,0), (4,2)`. -/
def isActiveStep (s : Fin 5) (u : Fin 4) : Bool :=
  (s.val == 0 && (u.val == 0 || u.val == 3)) ||
  (s.val == 1 && u.val == 0) ||
  (s.val == 2 && u.val == 3) ||
  (s.val == 3 && u.val == 1) ||
  (s.val == 4 && (u.val == 0 || u.val == 2))

private theorem stepK23_active_tight :
    ∀ (s1 s2 : Fin 5) (u1 u2 : Fin 4),
      isActiveStep s1 u1 = true → isActiveStep s2 u2 = true →
      phiK23 (stepK23 s1 u1).1 (stepK23 s2 u2).1 +
        hammingDistNat 2 (stepK23 s1 u1).2.val (stepK23 s2 u2).2.val =
      phiK23 s1 s2 + hammingDistNat 2 u1.val u2.val := by
  decide

/-- Along active trajectories, `runSteps m` preserves the `K_{2,3}` state distance with equality. -/
private theorem runSteps_active_tight :
    ∀ (m : Nat) (s1 s2 : Fin 5) (u1 u2 : Fin m → Fin 4),
      (∀ t : Fin m, isActiveStep (runSteps t.val s1 (fun j => u1 ⟨j.val, by omega⟩)).1 (u1 t) = true) →
      (∀ t : Fin m, isActiveStep (runSteps t.val s2 (fun j => u2 ⟨j.val, by omega⟩)).1 (u2 t) = true) →
      phiK23 (runSteps m s1 u1).1 (runSteps m s2 u2).1 +
        sumFin m (fun t => hammingDistNat 2 ((runSteps m s1 u1).2 t).val ((runSteps m s2 u2).2 t).val) =
      phiK23 s1 s2 + sumFin m (fun t => hammingDistNat 2 (u1 t).val (u2 t).val)
  | 0, s1, s2, _, _, _, _ => by simp [runSteps, sumFin]
  | m + 1, s1, s2, u1, u2, ha1, ha2 => by
    have ih := runSteps_active_tight m s1 s2 (fun t => u1 t.castSucc) (fun t => u2 t.castSucc)
      (fun t => ha1 t.castSucc) (fun t => ha2 t.castSucc)
    let r1 := runSteps m s1 (fun t => u1 t.castSucc)
    let r2 := runSteps m s2 (fun t => u2 t.castSucc)
    have hact1 : isActiveStep r1.1 (u1 (Fin.last m)) = true := ha1 (Fin.last m)
    have hact2 : isActiveStep r2.1 (u2 (Fin.last m)) = true := ha2 (Fin.last m)
    have hstep := stepK23_active_tight r1.1 r2.1 (u1 (Fin.last m)) (u2 (Fin.last m)) hact1 hact2
    simp only [runSteps, sumFin]
    have hsnoc : sumFin m (fun i => hammingDistNat 2
          (finSnoc r1.2 (stepK23 r1.1 (u1 (Fin.last m))).2 i.castSucc).val
          (finSnoc r2.2 (stepK23 r2.1 (u2 (Fin.last m))).2 i.castSucc).val) =
        sumFin m (fun i => hammingDistNat 2 (r1.2 i).val (r2.2 i).val) := by
      apply sumFin_congr; intro i; rw [finSnoc_castSucc, finSnoc_castSucc]
    change phiK23 (stepK23 r1.1 (u1 (Fin.last m))).1 (stepK23 r2.1 (u2 (Fin.last m))).1 +
      (sumFin m (fun i => hammingDistNat 2
          (finSnoc r1.2 (stepK23 r1.1 (u1 (Fin.last m))).2 i.castSucc).val
          (finSnoc r2.2 (stepK23 r2.1 (u2 (Fin.last m))).2 i.castSucc).val) +
       hammingDistNat 2
          (finSnoc r1.2 (stepK23 r1.1 (u1 (Fin.last m))).2 (Fin.last m)).val
          (finSnoc r2.2 (stepK23 r2.1 (u2 (Fin.last m))).2 (Fin.last m)).val) =
      phiK23 s1 s2 +
        (sumFin m (fun i => hammingDistNat 2 (u1 i.castSucc).val (u2 i.castSucc).val) +
         hammingDistNat 2 (u1 (Fin.last m)).val (u2 (Fin.last m)).val)
    rw [hsnoc, finSnoc_last, finSnoc_last]
    dsimp only [r1, r2] at hstep ⊢
    omega

/-- For every `k` and every pair of parties `p, q`, the right-hand and weighted left-hand distances agree, so `F_{6+k}` is superbalanced. -/
theorem family_superbalanced (k : Nat) (p q : Fin (6 + k + 1)) :
    outputDist (familySteps k) (familyOccR k p) (familyOccR k q) =
      inputDist (familySteps k) (familyOccL k p) (familyOccL k q) := by
  have family_party_active_trace (k : Nat) (p : Fin (6 + k + 1)) :
      isActiveInit (familyOccL k p).initBits = true ∧
      (∀ t : Fin (familySteps k),
        isActiveStep (runSteps t.val (initK23 (familyOccL k p).initBits).1
          (fun j => (familyOccL k p).stepBits ⟨j.val, by omega⟩)).1 ((familyOccL k p).stepBits t) = true) ∧
      (runSteps (familySteps k) (initK23 (familyOccL k p).initBits).1 (familyOccL k p).stepBits).1 =
        baseCapState (partyBaseRep k p) := by
    rcases p with ⟨pv, hpv⟩
    by_cases hp0 : pv = 0
    · subst hp0
      have hrep : partyBaseRep k ⟨0, hpv⟩ = ⟨0, by decide +revert⟩ := by unfold partyBaseRep; simp
      have hin : (initK23 (familyOccL k ⟨0, hpv⟩).initBits).1 = ⟨4, by decide +revert⟩ := by dsimp only [familyOccL]; rfl
      refine ⟨by dsimp only [familyOccL, isActiveInit]; rfl, fun t => ?_, ?_⟩
      · have hc := runSteps_const ⟨4, by decide +revert⟩ ⟨0, by decide +revert⟩ ⟨0, by decide +revert⟩ rfl t.val
        have hst : (fun j : Fin t.val => (familyOccL k ⟨0, hpv⟩).stepBits ⟨j.val, by omega⟩) = fun _ => ⟨0, by decide +revert⟩ := by
          funext j; simp [familyOccL]
        have hst' : (familyOccL k ⟨0, hpv⟩).stepBits t = ⟨0, by decide +revert⟩ := by simp [familyOccL]
        rw [hin, hst, hst', hc]; rfl
      · have hc := runSteps_const ⟨4, by decide +revert⟩ ⟨0, by decide +revert⟩ ⟨0, by decide +revert⟩ rfl (familySteps k)
        have hst : (familyOccL k ⟨0, hpv⟩).stepBits = fun _ => ⟨0, by decide +revert⟩ := by funext t; simp [familyOccL]
        rw [hin, hst, hc, hrep]; rfl
    by_cases hp1 : pv = 1
    · subst hp1
      have hrep : partyBaseRep k ⟨1, hpv⟩ = ⟨1, by decide +revert⟩ := by unfold partyBaseRep; simp
      have hin : (initK23 (familyOccL k ⟨1, hpv⟩).initBits).1 = ⟨1, by decide +revert⟩ := by dsimp only [familyOccL]; rfl
      refine ⟨by dsimp only [familyOccL, isActiveInit]; rfl, fun t => ?_, ?_⟩
      · have hc := runSteps_const ⟨1, by decide +revert⟩ ⟨0, by decide +revert⟩ ⟨0, by decide +revert⟩ rfl t.val
        have hst : (fun j : Fin t.val => (familyOccL k ⟨1, hpv⟩).stepBits ⟨j.val, by omega⟩) = fun _ => ⟨0, by decide +revert⟩ := by
          funext j; simp [familyOccL]
        have hst' : (familyOccL k ⟨1, hpv⟩).stepBits t = ⟨0, by decide +revert⟩ := by simp [familyOccL]
        rw [hin, hst, hst', hc]; rfl
      · have hc := runSteps_const ⟨1, by decide +revert⟩ ⟨0, by decide +revert⟩ ⟨0, by decide +revert⟩ rfl (familySteps k)
        have hst : (familyOccL k ⟨1, hpv⟩).stepBits = fun _ => ⟨0, by decide +revert⟩ := by funext t; simp [familyOccL]
        rw [hin, hst, hc, hrep]; rfl
    by_cases hp2 : pv = 2
    · subst hp2
      have hrep : partyBaseRep k ⟨2, hpv⟩ = ⟨2, by decide +revert⟩ := by unfold partyBaseRep; simp
      have hin : (initK23 (familyOccL k ⟨2, hpv⟩).initBits).1 = ⟨2, by decide +revert⟩ := by dsimp only [familyOccL]; rfl
      refine ⟨by dsimp only [familyOccL, isActiveInit]; rfl, fun t => ?_, ?_⟩
      · have hc := runSteps_const ⟨2, by decide +revert⟩ ⟨3, by decide +revert⟩ ⟨3, by decide +revert⟩ rfl t.val
        have hst : (fun j : Fin t.val => (familyOccL k ⟨2, hpv⟩).stepBits ⟨j.val, by omega⟩) = fun _ => ⟨3, by decide +revert⟩ := by
          funext j; simp [familyOccL]
        have hst' : (familyOccL k ⟨2, hpv⟩).stepBits t = ⟨3, by decide +revert⟩ := by simp [familyOccL]
        rw [hin, hst, hst', hc]; rfl
      · have hc := runSteps_const ⟨2, by decide +revert⟩ ⟨3, by decide +revert⟩ ⟨3, by decide +revert⟩ rfl (familySteps k)
        have hst : (familyOccL k ⟨2, hpv⟩).stepBits = fun _ => ⟨3, by decide +revert⟩ := by funext t; simp [familyOccL]
        rw [hin, hst, hc, hrep]; rfl
    by_cases hp3 : pv = 3
    · subst hp3
      have hrep : partyBaseRep k ⟨3, hpv⟩ = ⟨3, by decide +revert⟩ := by unfold partyBaseRep; simp
      have hin : (initK23 (familyOccL k ⟨3, hpv⟩).initBits).1 = ⟨0, by decide +revert⟩ := by dsimp only [familyOccL]; rfl
      refine ⟨by dsimp only [familyOccL, isActiveInit]; rfl, fun t => ?_, ?_⟩
      · have hc := runSteps_const ⟨0, by decide +revert⟩ ⟨3, by decide +revert⟩ ⟨3, by decide +revert⟩ rfl t.val
        have hst : (fun j : Fin t.val => (familyOccL k ⟨3, hpv⟩).stepBits ⟨j.val, by omega⟩) = fun _ => ⟨3, by decide +revert⟩ := by
          funext j; simp [familyOccL]
        have hst' : (familyOccL k ⟨3, hpv⟩).stepBits t = ⟨3, by decide +revert⟩ := by simp [familyOccL]
        rw [hin, hst, hst', hc]; rfl
      · have hc := runSteps_const ⟨0, by decide +revert⟩ ⟨3, by decide +revert⟩ ⟨3, by decide +revert⟩ rfl (familySteps k)
        have hst : (familyOccL k ⟨3, hpv⟩).stepBits = fun _ => ⟨3, by decide +revert⟩ := by funext t; simp [familyOccL]
        rw [hin, hst, hc, hrep]; rfl
    by_cases hp4 : pv = 4
    · subst hp4
      have hrep : partyBaseRep k ⟨4, hpv⟩ = ⟨4, by decide +revert⟩ := by unfold partyBaseRep; simp
      have hin : (initK23 (familyOccL k ⟨4, hpv⟩).initBits).1 = ⟨0, by decide +revert⟩ := by dsimp only [familyOccL]; rfl
      refine ⟨by dsimp only [familyOccL, isActiveInit]; rfl, fun t => ?_, ?_⟩
      · have hc := runSteps_const ⟨0, by decide +revert⟩ ⟨3, by decide +revert⟩ ⟨3, by decide +revert⟩ rfl t.val
        have hst : (fun j : Fin t.val => (familyOccL k ⟨4, hpv⟩).stepBits ⟨j.val, by omega⟩) = fun _ => ⟨3, by decide +revert⟩ := by
          funext j; simp [familyOccL]
        have hst' : (familyOccL k ⟨4, hpv⟩).stepBits t = ⟨3, by decide +revert⟩ := by simp [familyOccL]
        rw [hin, hst, hst', hc]; rfl
      · have hc := runSteps_const ⟨0, by decide +revert⟩ ⟨3, by decide +revert⟩ ⟨3, by decide +revert⟩ rfl (familySteps k)
        have hst : (familyOccL k ⟨4, hpv⟩).stepBits = fun _ => ⟨3, by decide +revert⟩ := by funext t; simp [familyOccL]
        rw [hin, hst, hc, hrep]; rfl
    by_cases hp5 : pv = 5
    · subst hp5
      have hrep : partyBaseRep k ⟨5, hpv⟩ = ⟨5, by decide +revert⟩ := by unfold partyBaseRep; simp
      have hin : (initK23 (familyOccL k ⟨5, hpv⟩).initBits).1 = ⟨3, by decide +revert⟩ := by dsimp only [familyOccL]; rfl
      refine ⟨by dsimp only [familyOccL, isActiveInit]; rfl, fun t => ?_, ?_⟩
      · have hc := runSteps_const ⟨3, by decide +revert⟩ ⟨1, by decide +revert⟩ ⟨1, by decide +revert⟩ rfl t.val
        have hst : (fun j : Fin t.val => (familyOccL k ⟨5, hpv⟩).stepBits ⟨j.val, by omega⟩) = fun _ => ⟨1, by decide +revert⟩ := by
          funext j; simp [familyOccL]
        have hst' : (familyOccL k ⟨5, hpv⟩).stepBits t = ⟨1, by decide +revert⟩ := by simp [familyOccL]
        rw [hin, hst, hst', hc]; rfl
      · have hc := runSteps_const ⟨3, by decide +revert⟩ ⟨1, by decide +revert⟩ ⟨1, by decide +revert⟩ rfl (familySteps k)
        have hst : (familyOccL k ⟨5, hpv⟩).stepBits = fun _ => ⟨1, by decide +revert⟩ := by funext t; simp [familyOccL]
        rw [hin, hst, hc, hrep]; rfl
    by_cases hpO : pv = 6 + k
    · subst hpO
      have hrep : partyBaseRep k ⟨6 + k, hpv⟩ = ⟨6, by decide +revert⟩ := by
        unfold partyBaseRep; simp [(_nat_ge6_props (Nat.le_add_right 6 k)).1]
      rcases _nat_ge6_props (Nat.le_add_right 6 k) with ⟨_, _, hne1, hne2, hne3, hne4, hne5⟩
      have hne : ¬ (6 + k < 6 + k) := Nat.lt_irrefl (6 + k)
      have hin_eq : (familyOccL k ⟨6 + k, hpv⟩).initBits = ⟨0, by decide +revert⟩ := by
        simp [familyOccL, hne1, hne2, hne3, hne4, hne5, hne]
      refine ⟨by rw [hin_eq]; rfl, fun t => ?_, ?_⟩
      · have hc := runSteps_const ⟨4, by decide +revert⟩ ⟨0, by decide +revert⟩ ⟨0, by decide +revert⟩ rfl t.val
        have hst : (fun j : Fin t.val => (familyOccL k ⟨6 + k, hpv⟩).stepBits ⟨j.val, by omega⟩) = fun _ => ⟨0, by decide +revert⟩ := by
          funext j; simp [familyOccL, hne1, hne2, hne3, hne4, hne5]
        have hst' : (familyOccL k ⟨6 + k, hpv⟩).stepBits t = ⟨0, by decide +revert⟩ := by
          simp [familyOccL, hne1, hne2, hne3, hne4, hne5]
        rw [hin_eq, hst, hst']; simp only [initK23, hc]; rfl
      · have hc := runSteps_const ⟨4, by decide +revert⟩ ⟨0, by decide +revert⟩ ⟨0, by decide +revert⟩ rfl (familySteps k)
        have hst : (familyOccL k ⟨6 + k, hpv⟩).stepBits = fun _ => ⟨0, by decide +revert⟩ := by
          funext t; simp [familyOccL, hne1, hne2, hne3, hne4, hne5]
        rw [hin_eq, hst]; simp only [initK23, hc, hrep]; rfl
    · have hge6 : 6 ≤ pv := by omega
      have hlt6k : pv < 6 + k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpv) hpO
      rcases _nat_ge6_props hge6 with ⟨_, hne0, hne1, hne2, hne3, hne4, hne5⟩
      have hneO : ¬ (pv = 6 + k) := hpO
      by_cases hpar : (pv - 6) % 2 = 0
      · have hrep : partyBaseRep k ⟨pv, hpv⟩ = ⟨1, by decide +revert⟩ := by
          unfold partyBaseRep; simp [(_nat_ge6_props hge6).1, hneO, hpar]
        have hilt : (pv - 6) / 2 < familySteps k := by unfold familySteps; omega
        have hin_eq : (familyOccL k ⟨pv, hpv⟩).initBits = ⟨7, by decide +revert⟩ := by
          simp [familyOccL, hne1, hne2, hne3, hne4, hne5, hge6, hlt6k, hpar]
        refine ⟨by rw [hin_eq]; rfl, fun t => ?_, ?_⟩
        · have hrun := runSteps_a_party ((pv - 6) / 2) t.val
          have hst : (fun j : Fin t.val => (familyOccL k ⟨pv, hpv⟩).stepBits ⟨j.val, by omega⟩) =
              (fun j : Fin t.val => if j.val < (pv - 6) / 2 then ⟨3, by decide +revert⟩ else ⟨0, by decide +revert⟩) := by
            funext j; simp [familyOccL, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar]
          have hst' : (familyOccL k ⟨pv, hpv⟩).stepBits t =
              (if t.val < (pv - 6) / 2 then ⟨3, by decide +revert⟩ else ⟨0, by decide +revert⟩) := by
            simp [familyOccL, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar]
          rw [hin_eq, hst, hst']; simp only [initK23, hrun]
          by_cases hlt : t.val < (pv - 6) / 2
          · have hnot : ¬ ((pv - 6) / 2 < t.val) := by omega
            simp [hlt, hnot]; rfl
          · by_cases heq : t.val = (pv - 6) / 2
            · have hnot : ¬ ((pv - 6) / 2 < t.val) := by omega
              simp [hlt, hnot]; rfl
            · have hgt : (pv - 6) / 2 < t.val := by omega
              simp [hlt, hgt]; rfl
        · have hrun := runSteps_a_party ((pv - 6) / 2) (familySteps k)
          have hst : (familyOccL k ⟨pv, hpv⟩).stepBits =
              (fun t : Fin (familySteps k) => if t.val < (pv - 6) / 2 then ⟨3, by decide +revert⟩ else ⟨0, by decide +revert⟩) := by
            funext t; simp [familyOccL, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar]
          rw [hin_eq, hst]; simp only [initK23, hrun, hilt, ↓reduceIte, hrep]; rfl
      · have hrep : partyBaseRep k ⟨pv, hpv⟩ = ⟨2, by decide +revert⟩ := by
          unfold partyBaseRep; simp [(_nat_ge6_props hge6).1, hneO, hpar]
        have hilt : (pv - 7) / 2 < familySteps k := by unfold familySteps; omega
        have hin_eq : (familyOccL k ⟨pv, hpv⟩).initBits = ⟨0, by decide +revert⟩ := by
          simp [familyOccL, hne1, hne2, hne3, hne4, hne5, hge6, hlt6k, hpar]
        refine ⟨by rw [hin_eq]; rfl, fun t => ?_, ?_⟩
        · have hrun := runSteps_b_party ((pv - 7) / 2) t.val
          have hst : (fun j : Fin t.val => (familyOccL k ⟨pv, hpv⟩).stepBits ⟨j.val, by omega⟩) =
              (fun j : Fin t.val => if j.val < (pv - 7) / 2 then ⟨0, by decide +revert⟩
                else if j.val = (pv - 7) / 2 then ⟨2, by decide +revert⟩ else ⟨3, by decide +revert⟩) := by
            funext j; simp [familyOccL, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar]
          have hst' : (familyOccL k ⟨pv, hpv⟩).stepBits t =
              (if t.val < (pv - 7) / 2 then ⟨0, by decide +revert⟩
               else if t.val = (pv - 7) / 2 then ⟨2, by decide +revert⟩ else ⟨3, by decide +revert⟩) := by
            simp [familyOccL, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar]
          rw [hin_eq, hst, hst']; simp only [initK23, hrun]
          by_cases hlt : t.val < (pv - 7) / 2
          · have hnot : ¬ ((pv - 7) / 2 < t.val) := by omega
            simp [hlt, hnot]; rfl
          · by_cases heq : t.val = (pv - 7) / 2
            · simp [heq]; rfl
            · have hgt : (pv - 7) / 2 < t.val := by omega
              simp [hlt, heq, hgt]; rfl
        · have hrun := runSteps_b_party ((pv - 7) / 2) (familySteps k)
          have hst : (familyOccL k ⟨pv, hpv⟩).stepBits =
              (fun t : Fin (familySteps k) => if t.val < (pv - 7) / 2 then ⟨0, by decide +revert⟩
                else if t.val = (pv - 7) / 2 then ⟨2, by decide +revert⟩ else ⟨3, by decide +revert⟩) := by
            funext t; simp [familyOccL, hne0, hne1, hne2, hne3, hne4, hne5, hneO, hpar]
          rw [hin_eq, hst]; simp only [initK23, hrun, hilt, ↓reduceIte, hrep]; rfl
  have capF6_base_tight :
      ∀ q1 q2 : Fin 7,
        hammingDistNat 20 (baseCapOccR q1).val (baseCapOccR q2).val =
          phiK23 (baseCapState q1) (baseCapState q2) +
            weightedHammingDistNat 9 capAlpha (baseCapOccL q1).val (baseCapOccL q2).val := by
    decide +revert
  have initK23_active_tight :
      ∀ x1 x2 : Fin 8, isActiveInit x1 = true → isActiveInit x2 = true →
        phiK23 (initK23 x1).1 (initK23 x2).1 + boolDist (initK23 x1).2 (initK23 x2).2 =
          hammingDistNat 3 x1.val x2.val := by
    decide +revert
  rw [← family_boundary_conditions k p, ← family_boundary_conditions k q]
  unfold outputDist inputDist runTransducer
  dsimp only
  rcases family_party_active_trace k p with ⟨hi_p, hs_p, hcap_p⟩
  rcases family_party_active_trace k q with ⟨hi_q, hs_q, hcap_q⟩
  have h1 := initK23_active_tight (familyOccL k p).initBits (familyOccL k q).initBits hi_p hi_q
  have h2 := runSteps_active_tight (familySteps k)
    (initK23 (familyOccL k p).initBits).1 (initK23 (familyOccL k q).initBits).1
    (familyOccL k p).stepBits (familyOccL k q).stepBits hs_p hs_q
  have h3 := capF6_base_tight (partyBaseRep k p) (partyBaseRep k q)
  have hcapR_p : capF6 (runSteps (familySteps k) (initK23 (familyOccL k p).initBits).1 (familyOccL k p).stepBits).1
      (familyOccL k p).capBits = baseCapOccR (partyBaseRep k p) := by
    rw [hcap_p]; exact capF6_base_boundary (partyBaseRep k p)
  have hcapR_q : capF6 (runSteps (familySteps k) (initK23 (familyOccL k q).initBits).1 (familyOccL k q).stepBits).1
      (familyOccL k q).capBits = baseCapOccR (partyBaseRep k q) := by
    rw [hcap_q]; exact capF6_base_boundary (partyBaseRep k q)
  rw [hcap_p, hcap_q] at h2
  rw [hcapR_p, hcapR_q]
  change boolDist (initK23 (familyOccL k p).initBits).2 (initK23 (familyOccL k q).initBits).2 +
    sumFin (familySteps k) (fun t => hammingDistNat 2
      ((runSteps (familySteps k) (initK23 (familyOccL k p).initBits).1 (familyOccL k p).stepBits).2 t).val
      ((runSteps (familySteps k) (initK23 (familyOccL k q).initBits).1 (familyOccL k q).stepBits).2 t).val) +
    hammingDistNat 20 (baseCapOccR (partyBaseRep k p)).val (baseCapOccR (partyBaseRep k q)).val =
    hammingDistNat 3 (familyOccL k p).initBits.val (familyOccL k q).initBits.val +
    sumFin (familySteps k) (fun t => hammingDistNat 2 ((familyOccL k p).stepBits t).val ((familyOccL k q).stepBits t).val) +
    weightedHammingDistNat 9 capAlpha (baseCapOccL (partyBaseRep k p)).val (baseCapOccL (partyBaseRep k q)).val
  omega

end HECFacets

