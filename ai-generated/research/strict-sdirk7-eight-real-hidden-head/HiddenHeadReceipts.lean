module

public import HiddenHeadScalar

@[expose] public section
namespace SDIRK7HiddenHead
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def dataAZ : Receipt := ⟨[[80, 30, 81, 0, 0, 0], [63, 51, 45, 0, 0, 0], [85, 22, 76, 0, 0, 0], [82, 62, 21, 0, 0, 0], [26, 50, 0, 0, 0, 0], [20, 15, 21, 0, 0, 0], [61, 17, 100, 0, 0, 0]], [[0, 0, 0, 80, 30, 81], [25, 22, 79, 2, 66, 35], [20, 86, 90, 52, 44, 54], [4, 50, 95, 95, 73, 85], [11, 55, 88, 45, 4, 17], [76, 47, 23, 78, 83, 7], [15, 79, 0, 0, 0, 0]], [[23, 67, 54, 7, 54, 26], [60, 92, 76, 0, 68, 59], [98, 25, 37, 29, 90, 60], [65, 1, 74, 57, 22, 78], [18, 24, 51, 89, 89, 64], [85, 54, 70, 73, 95, 66]], [[15, 12, 94, 81, 95, 26], [18, 41, 17, 93, 41, 48], [45, 9, 89, 11, 44, 53], [25, 80, 88, 93, 10, 88], [67, 1, 92, 48, 66, 74], [52, 0, 43, 63, 40, 67]]⟩
theorem checkedAZData : wellformed dataAZ = true := by decide +kernel
theorem checkedAZAt0 : checkRange dataAZ 0 3 = true := by decide +kernel
theorem checkedAZAt3 : checkRange dataAZ 3 3 = true := by decide +kernel
theorem checkedAZAt6 : checkRange dataAZ 6 3 = true := by decide +kernel
theorem checkedAZAt9 : checkRange dataAZ 9 3 = true := by decide +kernel
theorem checkedAZAt12 : checkRange dataAZ 12 1 = true := by decide +kernel
#print axioms checkedAZAt0
def dataAA : Receipt := ⟨[[82, 80, 49, 13, 41, 45], [19, 16, 83, 49, 59, 72], [98, 51, 99, 49, 77, 42], [36, 91, 1, 78, 29, 84], [38, 79, 28, 66, 62, 76], [62, 32, 17, 74, 39, 67], [6, 48, 97, 53, 74, 51], [35, 59, 40, 15, 93, 56], [41, 17, 6, 19, 58, 24], [28, 33, 43, 44, 2, 27], [63, 52, 69, 58, 100, 47], [10, 90, 97, 20, 29, 44], [25, 40, 93, 77, 33, 24], [59, 68, 15, 59, 2, 7], [41, 42, 89, 69, 91, 58], [85, 27, 82, 25, 82, 99], [29, 25, 64, 44, 95, 93], [30, 52, 4, 39, 68, 43], [42, 40, 50, 92, 15, 87], [79, 48, 20, 6, 19, 35], [27, 48, 52, 7, 93, 89], [5, 65, 37, 22, 58, 66]], [[61, 96, 37, 57, 64, 80], [10, 3, 61, 100, 81, 80], [55, 49, 67, 24, 26, 41], [45, 45, 50, 97, 90, 7], [52, 80, 88, 13, 96, 85], [10, 84, 87, 85, 4, 47], [97, 36, 41, 88, 29, 4], [29, 45, 18, 81, 96, 83], [19, 68, 39, 3, 59, 59], [77, 35, 8, 42, 98, 20], [30, 72, 2, 30, 29, 51], [66, 13, 24, 94, 69, 14], [36, 27, 38, 50, 17, 68], [15, 19, 15, 1, 7, 69], [68, 0, 34, 3, 37, 85], [6, 10, 88, 19, 36, 26], [14, 58, 22, 81, 30, 37], [52, 3, 91, 5, 45, 10], [100, 52, 70, 47, 96, 66], [43, 51, 34, 21, 14, 98], [24, 57, 51, 50, 38, 84], [35, 81, 10, 50, 91, 12], [91, 11, 63, 92, 86, 68], [13, 49, 96, 66, 4, 93], [62, 16, 52, 17, 43, 38], [31, 69, 65, 49, 65, 66], [77, 87, 53, 94, 40, 69], [17, 81, 44, 44, 49, 80], [68, 76, 85, 12, 80, 17], [6, 96, 13, 53, 4, 6], [38, 19, 79, 84, 25, 71], [6, 58, 73, 70, 86, 66], [61, 20, 66, 67, 66, 87], [33, 37, 27, 19, 41, 5], [79, 60, 69, 54, 28, 64], [58, 81, 94, 96, 12, 24], [11, 54, 9, 26, 98, 66], [80, 55, 82, 3, 3, 89], [35, 54, 69, 25, 57, 94], [73, 0, 94, 44, 78, 69], [6, 44, 41, 75, 56, 74], [33, 57, 22, 89, 26, 49], [64, 54, 79, 69, 84, 98]], [[31, 60, 48, 68, 56, 38], [94, 35, 14, 45, 60, 41], [65, 42, 58, 74, 17, 13], [87, 61, 46, 82, 17, 38], [25, 51, 91, 83, 64, 30], [95, 40, 88, 16, 10, 36], [75, 63, 60, 57, 87, 79], [6, 29, 88, 8, 87, 31], [78, 96, 72, 93, 46, 68], [86, 56, 31, 92, 2, 72], [24, 29, 16, 88, 26, 95], [68, 38, 31, 21, 51, 89], [70, 87, 48, 80, 63, 23], [41, 3, 65, 14, 62, 94], [82, 13, 84, 87, 16, 73], [12, 57, 46, 10, 57, 58], [69, 24, 7, 93, 51, 23], [79, 2, 17, 30, 23, 50], [4, 67, 13, 78, 68, 48], [11, 25, 58, 68, 62, 18], [15, 2, 36, 64, 79, 7], [32, 16, 47, 2, 32, 39], [95, 4, 71, 59, 20, 54], [0, 91, 11, 85, 86, 38], [71, 27, 32, 54, 71, 72], [3, 84, 38, 13, 15, 47], [65, 38, 47, 8, 8, 18], [41, 51, 65, 14, 13, 84], [23, 75, 40, 85, 76, 14], [96, 5, 25, 83, 21, 85], [19, 61, 49, 37, 9, 1], [8, 3, 62, 23, 98, 43], [98, 38, 72, 97, 87, 61], [55, 94, 63, 92, 47, 86], [14, 24, 32, 49, 54, 61], [90, 52, 0, 6, 13, 39], [80, 19, 71, 49, 97, 26], [87, 98, 10, 89, 61, 73], [28, 79, 50, 48, 46, 94], [57, 23, 45, 94, 73, 97], [21, 11, 53, 72, 86, 56], [26, 84, 39, 21, 97, 52]], [[100, 80, 44, 52, 14, 87], [45, 38, 99, 15, 44, 19], [41, 12, 0, 69, 57, 37], [20, 26, 56, 51, 16, 89], [82, 67, 100, 42, 21, 85], [88, 87, 52, 11, 12, 0], [64, 65, 43, 46, 74, 99], [8, 100, 23, 16, 93, 67], [20, 88, 32, 45, 10, 10], [72, 23, 49, 32, 54, 65], [53, 33, 35, 8, 50, 1], [16, 67, 90, 92, 76, 87], [90, 73, 55, 59, 57, 9], [35, 75, 55, 32, 21, 8], [47, 63, 72, 24, 92, 74], [47, 95, 49, 55, 15, 81], [83, 43, 0, 51, 58, 77], [35, 0, 26, 63, 61, 59], [33, 22, 66, 84, 93, 6], [1, 92, 24, 45, 91, 60], [38, 11, 75, 21, 73, 24]]⟩
theorem checkedAAData : wellformed dataAA = true := by decide +kernel
theorem checkedAAAt0 : checkRange dataAA 0 3 = true := by decide +kernel
theorem checkedAAAt3 : checkRange dataAA 3 3 = true := by decide +kernel
theorem checkedAAAt6 : checkRange dataAA 6 3 = true := by decide +kernel
theorem checkedAAAt9 : checkRange dataAA 9 3 = true := by decide +kernel
theorem checkedAAAt12 : checkRange dataAA 12 3 = true := by decide +kernel
theorem checkedAAAt15 : checkRange dataAA 15 3 = true := by decide +kernel
theorem checkedAAAt18 : checkRange dataAA 18 3 = true := by decide +kernel
theorem checkedAAAt21 : checkRange dataAA 21 3 = true := by decide +kernel
theorem checkedAAAt24 : checkRange dataAA 24 3 = true := by decide +kernel
theorem checkedAAAt27 : checkRange dataAA 27 3 = true := by decide +kernel
theorem checkedAAAt30 : checkRange dataAA 30 3 = true := by decide +kernel
theorem checkedAAAt33 : checkRange dataAA 33 3 = true := by decide +kernel
theorem checkedAAAt36 : checkRange dataAA 36 3 = true := by decide +kernel
theorem checkedAAAt39 : checkRange dataAA 39 3 = true := by decide +kernel
theorem checkedAAAt42 : checkRange dataAA 42 3 = true := by decide +kernel
theorem checkedAAAt45 : checkRange dataAA 45 3 = true := by decide +kernel
theorem checkedAAAt48 : checkRange dataAA 48 3 = true := by decide +kernel
theorem checkedAAAt51 : checkRange dataAA 51 3 = true := by decide +kernel
theorem checkedAAAt54 : checkRange dataAA 54 3 = true := by decide +kernel
theorem checkedAAAt57 : checkRange dataAA 57 3 = true := by decide +kernel
theorem checkedAAAt60 : checkRange dataAA 60 3 = true := by decide +kernel
theorem checkedAAAt63 : checkRange dataAA 63 1 = true := by decide +kernel
#print axioms checkedAAAt0
def dataAG : Receipt := ⟨[[26, 39, 74, 0, 0, 0], [100, 97, 27, 0, 0, 0], [12, 79, 12, 0, 0, 0], [49, 65, 13, 0, 0, 0], [47, 10, 41, 0, 0, 0], [66, 19, 92, 0, 0, 0], [87, 28, 94, 0, 0, 0], [55, 98, 86, 0, 0, 0], [7, 2, 14, 0, 0, 0], [15, 56, 15, 0, 0, 0], [0, 83, 7, 0, 0, 0], [27, 61, 37, 0, 0, 0], [10, 1, 48, 0, 0, 0], [9, 45, 73, 0, 0, 0], [71, 73, 31, 0, 0, 0], [61, 53, 94, 0, 0, 0], [30, 84, 81, 0, 0, 0], [85, 74, 34, 0, 0, 0], [50, 87, 50, 0, 0, 0]], [[43, 9, 93, 22, 53, 6], [75, 48, 81, 87, 65, 52], [66, 33, 43, 37, 95, 29], [31, 0, 81, 65, 36, 32], [38, 77, 30, 21, 5, 1], [74, 59, 86, 5, 67, 42], [96, 30, 57, 56, 4, 67], [45, 45, 61, 57, 18, 43], [64, 76, 77, 98, 76, 6], [99, 81, 60, 32, 1, 13], [60, 48, 13, 15, 10, 56], [84, 45, 89, 56, 41, 68], [60, 38, 67, 88, 67, 12], [85, 50, 43, 80, 46, 12], [84, 9, 55, 93, 17, 87], [38, 0, 67, 97, 88, 20], [64, 92, 77, 51, 91, 12], [93, 25, 43, 97, 7, 65], [4, 8, 54, 0, 0, 0]], [[82, 12, 89, 20, 2, 12], [35, 32, 91, 0, 98, 63], [13, 93, 67, 77, 69, 9], [2, 75, 48, 85, 89, 81], [53, 64, 84, 24, 54, 97], [10, 20, 4, 62, 96, 19], [24, 54, 2, 48, 13, 100], [13, 19, 4, 6, 68, 67], [63, 51, 63, 8, 60, 78], [45, 33, 49, 68, 16, 65], [71, 90, 24, 38, 77, 4], [8, 59, 3, 41, 23, 20], [41, 53, 99, 21, 46, 35], [86, 82, 93, 37, 92, 2], [84, 82, 24, 50, 36, 12], [17, 44, 31, 97, 98, 4], [17, 76, 25, 73, 26, 3], [89, 87, 86, 29, 24, 56]], [[11, 7, 50, 89, 35, 97], [58, 13, 75, 3, 80, 63], [47, 65, 87, 91, 24, 84], [47, 55, 7, 43, 54, 49], [18, 81, 48, 53, 85, 63], [87, 86, 39, 73, 93, 41], [96, 75, 50, 60, 68, 17], [71, 23, 83, 46, 18, 59], [1, 91, 91, 37, 32, 20], [88, 15, 82, 67, 54, 97], [77, 14, 0, 56, 19, 40], [42, 57, 49, 36, 36, 27], [59, 83, 35, 53, 16, 94], [85, 75, 93, 91, 98, 69], [81, 30, 99, 71, 84, 22], [45, 77, 65, 36, 73, 86], [48, 69, 94, 57, 14, 38], [90, 69, 1, 30, 49, 64]]⟩
theorem checkedAGData : wellformed dataAG = true := by decide +kernel
theorem checkedAGAt0 : checkRange dataAG 0 3 = true := by decide +kernel
theorem checkedAGAt3 : checkRange dataAG 3 3 = true := by decide +kernel
theorem checkedAGAt6 : checkRange dataAG 6 3 = true := by decide +kernel
theorem checkedAGAt9 : checkRange dataAG 9 3 = true := by decide +kernel
theorem checkedAGAt12 : checkRange dataAG 12 3 = true := by decide +kernel
theorem checkedAGAt15 : checkRange dataAG 15 3 = true := by decide +kernel
theorem checkedAGAt18 : checkRange dataAG 18 3 = true := by decide +kernel
theorem checkedAGAt21 : checkRange dataAG 21 3 = true := by decide +kernel
theorem checkedAGAt24 : checkRange dataAG 24 3 = true := by decide +kernel
theorem checkedAGAt27 : checkRange dataAG 27 3 = true := by decide +kernel
theorem checkedAGAt30 : checkRange dataAG 30 3 = true := by decide +kernel
theorem checkedAGAt33 : checkRange dataAG 33 3 = true := by decide +kernel
theorem checkedAGAt36 : checkRange dataAG 36 1 = true := by decide +kernel
#print axioms checkedAGAt0
end SDIRK7HiddenHead
