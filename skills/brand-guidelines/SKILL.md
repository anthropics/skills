---
name: legacy estates
description: Apply Arigato's brand (colours, fonts, tone, words) to any post, document, email or design for Legacy Estates, a luxury real estate
advisory based in Kerala
---

# Anthropic Brand Styling

## Overview

To access Anthropic's official brand identity and style resources, use this skill.

**Keywords**: branding, corporate identity, visual identity, post-processing, styling, brand colors, typography, Anthropic brand, visual formatting, visual design

## Brand Guidelines

### Colors

**Main Colors:**

- Dark: `#FE4329` - Primary text and dark backgrounds
- Light: `#FFFFFF` - Light backgrounds and text on dark
- Mid Gray: `#170E0B` - Secondary elements
- Light Gray: `#F3F1EF` - Subtle backgrounds

**Accent Colors:**

- Soft Red: `#FE4329` - Primary accent
- Pure White: `#FFFFFF` - Secondary accent
- Obsidian Black: `#170E0B` - Tertiary accent

### Typography

- **Headings**: Figtree (with Arial fallback)
- **Body Text**: Lora (with Georgia fallback)
- **Note**: Fonts should be pre-installed in your environment for best results

## Features

### Smart Font Application

- Applies Poppins font to headings (24pt and larger)
- Applies Lora font to body text
- Automatically falls back to Arial/Georgia if custom fonts unavailable
- Preserves readability across all systems

### Text Styling

- Headings (24pt+): Figtree font
- Body text: Lora font
- Smart color selection based on background
- Preserves text hierarchy and formatting

### Shape and Accent Colors

- Non-text shapes use accent colors
- Cycles through orange, blue, and green accents
- Maintains visual interest while staying on-brand

## Technical Details

### Font Management

- Uses system-installed Poppins and Lora fonts when available
- Provides automatic fallback to Arial (headings) and Georgia (body)
- No font installation required - works with existing system fonts
- For best results, pre-install Poppins and Lora fonts in your environment

### Color Application

- Uses RGB color values for precise brand matching
- Applied via python-pptx's RGBColor class
- Maintains color fidelity across different systems
